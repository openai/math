module

public import OAI.NumberTheory.Langlands.LatticeModifications.Drop.Roots.Window
import OAI.NumberTheory.Langlands.AG.SpaceBase
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-!
# A seed in sunshine
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Drop.Roots

open Langlands

open Langlands.AG Function
variable {p : ℕ} [Fact p.Prime]
variable {n : ℕ}
variable {d : ℕ}
variable {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
open _root_.CategoryTheory Space Langlands.Witt Witness
local notation "CC" => CommAlgCat.of k
variable {X Y : Space k}

open ProjSpace QC
local notation "I" => Index n d
local notation "P" => ProjSpace X I
local notation "O" => O1 X I
local notation "o" => (none : Index n d)
local notation "U" => ProjSpace.Chart X o
local notation "j₀" => chart X o
variable (F : Family p n d X Y)
variable (s : Seed p n d k)
variable {A : CommAlgCat.{0} k}
variable {K : Type} [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p]

/-- A seed optimal at y. -/
structure Sun (y : Y (CC k)) : Prop where
  basis : Shows s.E (seen F y)
  good {K : Type} [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p]
      (φ : CC k ⟶ CC K) :
    Witness.Good (seen F (Y.map φ y)) (testVec s _)

omit [ZeroCast k p] [PerfectRing k p] [ZeroCast K p] [PerfectRing K p] in
private lemma base_ring (φ : CC k ⟶ A) :
    φ.hom.toRingHom = algebraMap k A :=
  RingHom.ext fun a => φ.hom.commutes a

lemma exists_sun [Witness.API p] (y : Y (CC k)) : ∃ s, Sun F s y := by
  obtain ⟨M,b⟩ := exists_shows (F.box.below y)
  obtain ⟨v,g⟩ := Witness.API.exists_vec (seen F y) (F.box.below y) (F.box.colength k y)
  refine ⟨⟨v,M⟩, b, fun φ => ?_⟩
  rw [← seen_map]
  unfold testVec
  rw [← base_ring φ]
  exact g _ _

section
omit [ZeroCast k p] [PerfectRing k p]

def center (x : X A) : ProjSpace.Chart X (none : Index n d) A :=
  ⟨x,0⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma center_probe (x : X A) : probe s (center x) = orig s A := by
  have e (j) : (probe s (center x)).col j = (orig s A).col j := by
    rw [probe,col_step,dots_o,map_one,one_smul]
    simp [dots_other, mix, center]
  exact Matrix.ext fun i j => congrFun (e j) i

lemma in_mix {v : I → A} [ZeroCast A p] [PerfectRing A p] {L : Lat p n A}
    (h : Shows (orig s A) L) (i : Fin n) (hs : In L ((step s A v).col i)) :
    In L (mix (testVec s A) (fun j => v (some (i,j)))) := by
  rw [col_step] at hs
  have eq (x z : Vec p n A) (r : WittVector p A) :
      algebraMap _ (Ghost p A) ∘ (r • x - z) = r • (algebraMap _ _ ∘ x) - (algebraMap _ _ ∘ z) := by
    funext j
    simp only [comp_apply, Pi.sub_apply, Pi.smul_apply, map_sub]
    rw [smul_eq_mul,map_mul,Algebra.smul_def]
  rw [In,eq] at hs
  simpa [In] using L.sub.sub_mem (L.sub.smul_mem ((WittVector.teichmuller p) (v none)) (h.cols i)) hs

end

variable {F s} {S : Set (ProjSpace X (Index n d)).Pt} {y : Y (CommAlgCat.of k k)}

omit [ZeroCast k p] [PerfectRing k p] in
lemma center_base (s : Seed p n d k) (x : X (CC k)) :
    probe s (center x) = s.E := by
  rw [center_probe]
  rfl

lemma Sun.center_sol (h : Sun F s y) (hs : Screen F s S) :
    point ((j₀).app (center (F.f.app y))) ⊥ ∈ S := by
  rw [window_solution hs y _ rfl,center_base]
  exact h.basis.cols

lemma Sun.clear_field (h : Sun F s y) (hs : Screen F s S)
    (φ : CC k ⟶ CC K) (x : P (CC K))
    (e : F.f.app (Y.map φ y) = (π _ _).app x) (hx : point x ⊥ ∈ S) :
    point x ⊥ ∈ window s := by
  have b := h.basis.map φ.hom.toRingHom
  erw [seen_map F y φ,base_ring φ] at b
  have ne := (b.coeff (F.box.colength K _)).2
  have van (w : (O).Frame x) (i) (j) : coords w (some (i,j)) = 0 := by
    have sol := (hs.2 _ x e w).mp hx
    exact congrFun (h.good φ _ (in_mix s b i (sol i))) j
  obtain ⟨w⟩ := Line.Frame.nonempty O x
  have unit : IsUnit (coords w o) := by
    obtain ⟨_ | ⟨i,j⟩,t⟩ := isUnit_coords w
    · exact t
    · exact (t.ne_zero (van w i j)).elim
  let r := w.scale unit.unit
  have ro : coords r o = 1 := by rw [coords_scale]; exact Units.inv_mul unit.unit
  have eq : (j₀).app (center x.base) = x := by
    refine point_ext_coords (e := ProjSpace.Chart.frame (center x.base)) (e' := r) rfl ?_
    change dots _ = _
    funext i
    rcases i with _ | ⟨i,j⟩
    · rw [dots_o,ro]
    · rw [dots_other,van]; rfl
  rw [← eq,mem_window,center_probe]; exact ne

lemma Sun.clear (h : Sun F s y) (hs : Screen F s S) :
    point (F.f.app y) ⊥ ∈ clearSky s S := by
  rintro ⟨z,⟨hz,bad⟩,e⟩
  have t := pb.isPullback (π X I) (ofPoint (F.f.app y))
  obtain ⟨q,rfl,_⟩ := t.exists_pt z ((ptSpec _).symm ⊥) (by rw [e,ptMap_ofPoint]; simp)
  obtain ⟨K,_,_,_,_,⟨⟨x,φ⟩,eq⟩,rfl⟩ := pointPerfect p q
  erw [ptMap_point] at hz bad
  exact bad (h.clear_field hs φ x (by erw [F.f.naturality]; exact eq.symm) hz)

variable (k) in
class RootProjective : Prop where
  uc (X : Space k) (J : Type) [Finite J] : UniversallyClosed (π X J)

lemma open_clear [RootProjective k] (hs : Screen F s S) :
    IsOpen (clearSky s S) :=
  ((RootProjective.uc X I).isClosedMap _ (hs.1.sdiff (open_window s))).isOpen_compl

end OAI.NumberTheory.Langlands.LatticeModifications.Drop.Roots
