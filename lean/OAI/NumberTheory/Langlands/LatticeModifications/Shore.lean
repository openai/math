module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Quay
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Atoll
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Depth
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Chisel
import OAI.NumberTheory.Langlands.LatticeModifications.Regular
import OAI.NumberTheory.Langlands.LatticeModifications.Tags.WittDepth

/-!
# Recognition of the mosaic tube at any depth

Cusps of the polygon tests vanish, and conversely, once anchored:
using a quotient pair through the depth, polygonal returns amount
to vanishing of the raw test after reducing modulo the tag.
Such a return aligns the last vertex with the first, giving a fixed
point under Frobenius. At an infinitesimal anchoring this forces both
to be standard. Thus it is a fixed-level split template to that depth.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.OAI.NumberTheory.Langlands.Witt Mosaic Polygon Coset

namespace FieldOver

variable {G : Ground} (F : FieldOver G) (t : Tag G.p F.K) (d : ℝ)

abbrev beach := Sand F.W (F.depth d)
abbrev spume := F.Frame ⧸ F.depth d
abbrev ashore : F.W →+* F.beach d := sand F.W (F.depth d)
abbrev surge : F.Frame →+* F.spume d := Ideal.Quotient.mk _

abbrev pebble := F.beach d ⧸ Ideal.span {F.ashore d t.α}
abbrev sieve : F.beach d →+* F.pebble t d := Ideal.Quotient.mk _

abbrev surfTag : (F.spume d)ˣ := Units.map (F.surge d).toMonoidHom t.z
lemma surf_val : algebraMap _ _ (F.ashore d t.α) = (F.surfTag t d).val := rfl

lemma leg : Leg (F.ashore d t.α) (F.sieve t d) := by
  apply Leg.quotient
  have one : IsLeftRegular (F.ashore d t.α) := by
    intro x y h
    dsimp only at h
    apply sand_inj
    exact (F.surfTag t d).isUnit.mul_right_inj.mp (by
      rw [← F.surf_val,← map_mul,← map_mul,h])
  exact ⟨one,fun x y h => one (by dsimp only; rw [mul_comm _ x,mul_comm _ y]; exact h)⟩

lemma sunken : ¬ IsUnit t.α := by
  obtain ⟨d,hd,hh⟩ := t.deep
  have he : F.ashore d t.α = F.ashore d G.p := by
    apply Ideal.Quotient.eq.mpr
    rw [Tags.comap_depth]
    exact hh
  intro h
  have hp := h.map (F.ashore d)
  rw [he] at hp
  have hi := (F.sand_local hd).map_nonunit _ hp
  have hs := hi.map WittVector.constantCoeff
  simp at hs

lemma pebble_local (hd : 0 < d) :
    IsLocalRing (F.pebble t d) ∧ IsLocalHom (F.sieve t d) := by
  have hx : ¬ IsUnit (F.ashore d t.α) :=
    fun h => F.sunken t ((F.sand_local hd).map_nonunit _ h)
  let : Nontrivial (F.beach d) := by
    cases subsingleton_or_nontrivial (F.beach d)
    · exact (hx (Subsingleton.elim 1 (F.ashore d t.α) ▸ isUnit_one)).elim
    · assumption
  let : Nontrivial (F.pebble t d) := Ideal.Quotient.nontrivial_iff.mpr
    (by rwa [Ne,Ideal.span_singleton_eq_top])
  let : IsLocalRing F.W := Tags.localRing
  let : IsLocalRing (F.beach d) :=
    IsLocalRing.of_surjective' (F.ashore d) Ideal.Quotient.mk_surjective
  exact ⟨IsLocalRing.of_surjective' (F.sieve t d) Ideal.Quotient.mk_surjective,
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective⟩

end FieldOver
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mosaic

variable {n : ℕ} {E : Type} {w : List (Step n E)} (a : Mosaic w)
  (l : a.Levels) {A B : Type} [CommRing A] [CommRing B]

lemma map_face (f : A →+* B) (g : a.Bases A) (z : Aˣ) (v) :
    Gauge.map f (a.face l g z v) =
      a.face l (a.sendBases f g) (Units.map f.toMonoidHom z) v := by
  funext i
  change send f (a.face l g z v i) = _
  revert i v; rw [forall_comm]
  refine a.vertex_cases ?_ ?_
  · intro i v h
    rw [face_boundary _ _ _ _ _ _ h,face_boundary _ _ _ _ _ _ h,dial_map]
  · intro p hp v
    rw [a.face_vertex l g _ ⟨p,hp⟩ v (a.exponents_ruler l),
      a.face_vertex l _ _ ⟨p,hp⟩ v (a.exponents_ruler l),map_mul,map_mul,dial_map,map_inv]
    rfl

lemma sendBases_surjective {f : A →+* B} (h : Function.Surjective f) (loc : IsLocalHom f) :
    Function.Surjective (a.sendBases f) := by
  intro g
  change Gauge n a.Block B at g
  exact Step.surjective_map_gauge h loc g

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic


namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
open _root_.OAI.NumberTheory.Langlands.Witt Polygon Coset Mosaic Filter _root_.Topology

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F}
variable (c : S.Center) (t : Tag R.p F.K) (h : ∀ j, C.tag j = t)
variable (d : ℝ)

def piers (u : C.Strings) : Placements c.profile.word
    (Submodule (F.beach d) (Fin R.n → F.spume d)) :=
  fun v => (silt (F.depth d) ((u c.i).lat v)).sub

lemma tube_piers (hd : 0 < d) (u : C.Strings) :
    u ∈ c.tube C t h d ↔ ∃ l g, c.piers d u = c.piers d (c.mint C t h l g) := by
  constructor
  · rintro ⟨_,⟨l,g,e⟩,n⟩
    refine ⟨l,g, funext fun p => ?_⟩
    rw [piers,piers, ← e]
    exact (close_silt _ (F.sand_local hd) _ _).mp ((n c.i).lat p)
  · rintro ⟨l,g,e⟩
    refine ⟨fun i => { c.mint C t h l g i with aux := (u i).aux, auxMod := (u i).auxMod },
      ⟨l,g,rfl⟩,fun i => ?_⟩
    rw [c.eq i]
    exact ⟨fun p => (close_silt _ (F.sand_local hd) _ _).mpr (congrFun e p), fun j => .refl ..⟩

lemma piers_mint (l) (g) :
    c.piers d (c.mint C t h l g) =
      quay _ (c.a.face l (c.a.sendBases (algebraMap _ _)
        (c.a.sendBases (F.ashore d) g)) (F.surfTag t d)) := by
  funext v
  rw [piers,mint_lat,silt,Coset.map_mk,c.a.map_face]
  rfl


variable (x : C.Framed)

abbrev raft (v) := Gauge.map (F.surge d) ((x c.i).latFrame v)

include h in
lemma route : Route (F.surfTag t d) ((c.strip x.data).map (F.ashore d)) (c.raft d x) := by
  intro i
  rw [raft, Tags.Framed.latFrame_succ,map_mul,map_mul,Step.map_diag,
    z_tag C t _ _ (h _)]
  rfl

include h in
private lemma follows :
    Follows (F.ashore d t.α) (F.sieve t d) (c.piers d x.strings) :=
  (c.route t h d x).follows (F.leg t d) (sand_inj _) (F.surf_val t d)

def beachTest : Prop :=
  c.chisel (Matrices.map ((F.sieve t d).comp (F.ashore d)) x.data) = 0

include h in
lemma beachTest_iff :
    c.beachTest t d x ↔ c.a.Returns (.of_unit (F.surf_val t d)) (c.piers d x.strings) := by
  rw [beachTest,chisel,c.a.cutters_iff_test]
  exact ((c.route t h d x).returns_iff (F.leg t d) (sand_inj _) (F.surf_val t d) c.a).symm


private lemma dock (hd : 0 < d) (white : x.pilot.badge.White)
    (close : Close (F.depth d) ((x.strings c.i).lat (Fin.last _)) ((x.strings c.i).lat 0)) :
    c.piers d x.strings 0 = fun _ => shore _ _ _ := by
  let u := x.strings c.i
  let P s := Close (F.depth s) (u.lat (Fin.last _)) (Coset.mk _ 1)
  obtain ⟨s,hs,hsp⟩ : ∃ s : ℝ, 0 < s ∧ P s :=
    (eventually_mem_nhdsWithin.and ((Scene.Framed.white_iff x).mp white c.i)).exists
  have next (r : ℝ) (hr : P r) : P (min d (R.p*r)) := by
    refine (close.mono (F.depth_anti (min_le_left ..))).trans
      (Close.mono ?_ (F.depth_anti (min_le_right ..)))
    let D := C.tags c.i
    have e : D.twist (Coset.mk _ 1) = Coset.mk _ 1 := by rw [Tags.twist_mk,map_one]
    change Close _ (u.lat 0) _
    rw [u.start,← e]
    exact Close.shiftMap _ _ _ _ hr (fun _ hy => Tags.frob_mem_depth.mpr hy)

  have pd : P d := by
    by_contra bad
    have iter n : P (R.p ^ n * s) := by
      induction n with
      | zero => simpa using hsp
      | succ n ih =>
        rw [pow_succ',mul_assoc]
        exact ((min_choice d _).imp
          (fun e => e ▸ next _ ih) (fun e => e ▸ next _ ih)).resolve_left bad
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (d/s) (show (1:ℝ) < R.p by
      exact_mod_cast (Fact.out : R.p.Prime).one_lt)
    exact bad (Close.mono (iter n) (F.depth_anti ((div_lt_iff₀ hs).mp hn).le))
  have e := (close_silt _ (F.sand_local hd) _ _).mp (close.symm.trans pd)
  rwa [show silt (F.depth d) (Coset.mk F.W (1 : Gauge R.n R.E F.Frame)) = Coset.mk _ 1 by
    rw [silt,Coset.map_mk,map_one]] at e

theorem tube_iff (hd : 0 < d) :
    x.strings ∈ c.tube C t h d ↔ x.pilot.badge.White ∧ c.beachTest t d x := by
  rw [c.beachTest_iff t h, c.tube_piers _ _ _ hd]
  constructor
  · rintro ⟨l,g,r⟩
    constructor
    · rw [Scene.Framed.white_iff]
      intro i
      rw [c.eq i]
      have last := (close_silt _ (F.sand_local hd) _ _).mpr
        (show (silt _ _).sub = (silt _ _).sub from congrFun r (Fin.last _))
      rw [mint_last] at last
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds hd)] with s hs
      exact last.mono (F.depth_anti hs)
    · rw [r,piers_mint]
      exact (c.a.boundaries_face _ (F.surf_val t d) _).returns

  · rintro ⟨white,r⟩
    have f := follows c t h d x
    have hb := r.boundaries f rfl
    have start := c.dock d x hd white ((close_silt _ (F.sand_local hd) _ _).mpr hb.last)
    obtain ⟨l⟩ := c.a.nonempty_levels
    let : IsLocalRing (F.pebble t d) := (F.pebble_local t d hd).1
    obtain ⟨g,hg⟩ := c.a.returns_face l (F.leg t d) (sand_inj _) (F.surf_val t d)
      ((F.pebble_local t d hd).2.map_nonunit) _ f r start
    obtain ⟨g,rfl⟩ := c.a.sendBases_surjective Ideal.Quotient.mk_surjective (F.sand_local hd) g
    refine ⟨l,g,?_⟩
    rw [piers_mint]
    exact hg

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
