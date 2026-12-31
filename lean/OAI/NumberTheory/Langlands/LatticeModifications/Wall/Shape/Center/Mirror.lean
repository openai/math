module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Boundary
public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Layout
public import OAI.NumberTheory.Langlands.LatticeModifications.Shore
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Enact

/-!
# Seeing returns at finite depth
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center

set_option autoImplicit false

open Profile

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
  (c : S.Center) (C : Scene S F) (t : Tag R.p F.K) (h : ∀ j, C.tag j = t)
  {A : Type} [CommRing A] (s : c.Charts A)
  (f : A →+* F.W) (g : c.Masks F.W)

open Coset Mosaic

variable (d : ℝ)

variable {C} in
def displayBox (x : C.Strings) : c.profile.BoxView (F.beach d) (F.spume d) :=
  (c.piers d x, fun i => (silt (F.depth d) ((x c.i).aux i)).sub ())

variable {C} in
abbrev Mirrors (x : C.Strings) (v : c.Roles (F.pebble t d)) : Prop :=
  Layout (sand_inj _) (F.sieve t d) (Inverts.of_unit (F.surf_val t d))
    (c.displayBox d x) v

variable {C t d c} in
lemma mirrors_iff {x : C.Strings} {v : c.Roles (F.pebble t d)} :
    c.Mirrors t d x v ↔
      Assembled (Inverts.of_unit (F.surf_val t d))
        (Cast.block (sand_inj _) (F.sieve t d) v) (c.piers d x) ∧
      ∀ i, (silt (F.depth d) ((x c.i).aux i)).sub () =
        modify (Cast.aux (sand_inj _) (F.sieve t d) v i) :=
  ⟨fun h => ⟨h.block, h.aux⟩, fun h => ⟨h.1, h.2⟩⟩

variable {C} in
lemma near_display (hd : 0 < d) (x y : C.Strings) :
    C.Near (.const d) x y ↔ c.displayBox d x = c.displayBox d y := by
  constructor
  · intro h
    apply Prod.ext
    · funext v
      exact (close_silt _ (F.sand_local hd) _ _).mp ((h c.i).lat v)
    · funext i
      exact congrFun ((close_silt _ (F.sand_local hd) _ _).mp ((h c.i).aux i)) ()
  · intro h i
    rw [c.eq i]
    refine ⟨fun v => (close_silt _ (F.sand_local hd) _ _).mpr ?_,
      fun j => (close_silt _ (F.sand_local hd) _ _).mpr ?_⟩
    · change (c.displayBox d x).1 v = (c.displayBox d y).1 v
      rw [h]
    · funext _
      change (c.displayBox d x).2 j = (c.displayBox d y).2 j
      rw [h]

lemma display_enact (l : c.a.Levels) (p : c.Masks F.W) :
    c.displayBox d (c.enact C t h l p) =
      Pose.view l (F.surfTag t d) (Pose.map (F.ashore d) p) := by
  apply Prod.ext
  · exact c.piers_mint t h d l p.1
  · funext i
    rw [displayBox]
    dsimp only
    rw [enact_aux, silt, Coset.map_mk, map_mul, Step.map_diag]
    rfl

local notation "r" => RingHom.comp (F.sieve t d) (F.ashore d)

lemma mirrors_enact (l : c.a.Levels) (p : c.Masks F.W) :
    c.Mirrors t d (c.enact C t h l p) (Pose.cast l (Pose.map r p)) := by
  rw [Mirrors, display_enact, Pose.map_comp]
  exact Pose.layout_view (sand_inj _) (F.leg t d) (F.surf_val t d) l _

variable {C t d c} in
lemma Mirrors.near_iff {x y : C.Strings} {v w : c.Roles (F.pebble t d)}
    (hx : c.Mirrors t d x v) (hy : c.Mirrors t d y w) (hd : 0 < d) :
    C.Near (.const d) x y ↔ v = w := by
  rw [c.near_display d hd]
  constructor
  · intro h
    rw [Mirrors, h] at hx
    exact Layout.eq_cast (F.leg t d) hx hy
  · rintro rfl
    exact Layout.eq_view hx hy

variable {d}

lemma face_near (hd : 0 < d) (x y : s.I → F.W)
    (hxy : ∀ i, F.sieve t d (F.ashore d (x i)) = F.sieve t d (F.ashore d (y i))) :
    C.Near (.const d) (c.face C t h s f g x) (c.face C t h s f g y) := by
  apply (Mirrors.near_iff (c.mirrors_enact ..) (c.mirrors_enact ..) hd).mpr
  rw [map_mul, map_mul, Chart.map_pose, Chart.map_pose, show r ∘ x = r ∘ y from funext hxy]

lemma showplace_iff (hd : 0 < d) {x : C.Strings} {v : c.Roles (F.pebble t d)}
    (hx : c.Mirrors t d x v) :
    x ∈ c.showplace C t h s f g d ↔ Cast.slide (Pose.map r g⁻¹) v ∈ s.troupe ((r).comp f) := by
  rw [map_inv, s.slide_mem_troupe]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨r ∘ y, ?_⟩
    rw [← Chart.map_pose, ← map_mul]
    exact ((Mirrors.near_iff hx (c.mirrors_enact ..) hd).mp hy).symm
  · rintro ⟨y, hy⟩
    have hr : Function.Surjective r :=
      (show Function.Surjective (F.sieve t d) from Ideal.Quotient.mk_surjective).comp
        (show Function.Surjective (F.ashore d) from Ideal.Quotient.mk_surjective)
    choose z hz using fun i => hr (y i)
    refine ⟨z, (Mirrors.near_iff hx (c.mirrors_enact ..) hd).mpr ?_⟩
    rw [map_mul, Chart.map_pose, show r ∘ z = y from funext hz, hy]

lemma pebble_nilpotent : IsNilpotent (R.p : F.pebble t d) := by
  obtain ⟨e, he, h⟩ := t.deep
  let x := (R.p : F.W) - t.α
  have hx : x ∈ Tags.integralDepth R.p F.K e := by
    rw [show x = -(t.α - R.p) from (neg_sub ..).symm]
    exact neg_mem h
  have hm (m : ℕ) :
      x ^ (m+1) ∈ Tags.integralDepth R.p F.K ((m+1 : ℝ)*e) := by
    induction m with
    | zero => simpa using hx
    | succ m ih =>
      rw [pow_succ, add_mul, one_mul, Tags.integralDepth, add_div, Nat.cast_succ]
      exact Witt.mul_mem_bracket ih hx
  obtain ⟨m, hm'⟩ := exists_nat_gt (d/e)
  have hm'' : d ≤ (m+1 : ℝ)*e :=
    (div_le_iff₀ he).mp (hm'.le.trans (le_add_of_nonneg_right zero_le_one))
  have hz : F.ashore d (x^(m+1)) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.comap_mono (F.depth_anti hm'')
    rw [Tags.comap_depth]
    exact hm m
  have hp : r x = R.p := by
    dsimp only [x]
    rw [map_sub, map_natCast, RingHom.comp_apply, (F.leg t d).zero, sub_zero]
  exact ⟨m+1, by rw [← hp, ← map_pow, RingHom.comp_apply, hz, map_zero]⟩

lemma digits (I : Type) [Finite I] {m : ℤ} (hm : 0 < m) :
    ∃ V : Set (I → ℤ), V.Finite ∧
      ∀ x : I → ℤ, ∃ y ∈ V, ∀ i, x i = y i + m * (x i / m) := by
  have : Finite (Set.Ico (0 : ℤ) m) := (Set.finite_Ico _ _).to_subtype
  refine ⟨Set.range (fun z : I → Set.Ico (0 : ℤ) m => fun i => (z i).val),
    Set.finite_range _, ?_⟩
  intro x
  refine ⟨fun i => x i % m,
    ⟨fun i => ⟨_, Int.emod_nonneg _ hm.ne', Int.emod_lt_of_pos _ hm⟩, rfl⟩,
    fun i => (Int.emod_add_mul_ediv _ _).symm⟩

lemma face_finite (hd : 0 < d) :
    ∃ V : Set (s.I → ℤ), V.Finite ∧ ∀ (x : s.I → ℤ), ∃ y ∈ V, ∀ g,
      C.Near (.const d) (c.face C t h s f g (fun i => x i))
        (c.face C t h s f g (fun i => y i)) := by
  obtain ⟨n, hn⟩ := pebble_nilpotent t (d := d)
  obtain ⟨V, fin, hV⟩ := digits s.I (pow_pos (Int.natCast_pos.mpr (Fact.out : R.p.Prime).pos) n)
  refine ⟨V, fin, fun x => ?_⟩
  obtain ⟨y, hy, xy⟩ := hV x
  refine ⟨y, hy, fun g => c.face_near C t h s f g hd _ _ (fun i => ?_)⟩
  change r (x i) = r (y i)
  rw [map_intCast, map_intCast, xy, Int.cast_add, Int.cast_mul, Int.cast_pow,
    Int.cast_natCast, hn, zero_mul, add_zero]
