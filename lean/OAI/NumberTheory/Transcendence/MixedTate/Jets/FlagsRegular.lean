module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.FlagsBasic
public import OAI.NumberTheory.Transcendence.MixedTate.Jets.JetRegular
public import OAI.NumberTheory.Transcendence.Groups.Affine.Null

/-! Algebraicity of flag actions (and changes of chart). -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets.Flags

open Groups Matrix Exponential.Siegel

/-- Algebraic denominator in a finite local algebra. -/
class ChartRing (R : Type) [CommRing R] [Algebra ℂ R] [Preaffine R] where
  regular_alg : Regular (algebraMap ℂ R)
  residue : R → ℂ
  regular_residue : Regular residue
  residue_test (z : R) : residue z ≠ 0 ↔ IsUnit z
  regular_inverse {X : Type} [Preaffine X] {f : X → R} :
    Regular f → (∀ x, IsUnit (f x)) → Regular (fun x => (residue (f x))⁻¹) →
      Regular (fun x => Ring.inverse (f x))

instance : ChartRing ℂ where
  regular_alg := regular_id
  residue := id
  regular_residue := regular_id
  residue_test _ := isUnit_iff_ne_zero.symm
  regular_inverse _ _ h := by simpa using h

instance {ι : Type} {r : ℕ} : ChartRing (Jet ι r) where
  regular_alg := Jet.regular_algebraMap
  residue := Jet.constant
  regular_residue := Jet.regular_constant
  residue_test _ := Jet.isUnit_iff.symm
  regular_inverse {X} _ {f} hf hu h := by
    let u (x : X) : Jet ι r := algebraMap ℂ _ (Jet.constant (f x))⁻¹
    have hr : Regular u := Jet.regular_algebraMap.comp h
    have he : Regular (fun x => u x * ∑ i ∈ Finset.range (r+1), (1 - f x * u x)^i) :=
      hr.mul (regular_finsetSum _ fun i _ => (regular_const.sub (hf.mul hr)).pow i)
    refine he.congr fun x => (hu x).mul_right_inj.mp ?_
    rw [Ring.mul_inverse_cancel _ (hu x)]
    apply Jet.mul_geom
    simp [u,Jet.isUnit_iff.mp (hu x)]

variable {g : ℕ} {R : Type} [CommRing R] [Algebra ℂ R] [Preaffine R] [ChartRing R]

/-- Principal equation for admissibility chart. -/
def den (a : GLFlag g) (z : Flag g R) : ℂ := ChartRing.residue (top a z).det

theorem admissible_den {a : GLFlag g} {z : Flag g R} :
    Admissible a z ↔ den a z ≠ 0 :=
  admissible_iff.trans (ChartRing.residue_test _).symm

variable [RegularAdd R] [RegularNeg R] [RegularMul R]

variable {X : Type} [Preaffine X] {a : X → GLFlag g} {z : X → Flag g R}

theorem regular_image (ha : Regular a) (hz : Regular z) :
    Regular (fun x => image (a x) (z x)) :=
  (regular_matrix fun i j =>
    ChartRing.regular_alg.comp (ha.units_val.matrix_apply i j)).matrix_mul
      (regular_matrix (by
        rintro (i | i) j
        · exact regular_const
        · exact (hz.matrix_apply i j).neg))

theorem regular_top (ha : Regular a) (hz : Regular z) :
    Regular (fun x => top (a x) (z x)) :=
  (regular_image ha hz).matrix_submatrix _ _

theorem regular_bottom (ha : Regular a) (hz : Regular z) :
    Regular (fun x => bottom (a x) (z x)) :=
  (regular_image ha hz).matrix_submatrix _ _

theorem regular_den (ha : Regular a) (hz : Regular z) :
    Regular (fun x => den (a x) (z x)) :=
  ChartRing.regular_residue.comp (regular_top ha hz).matrix_det

theorem regular_act_of_den (ha : Regular a) (hz : Regular z)
    (h : ∀ x, Admissible (a x) (z x)) (hi : Regular (fun x => (den (a x) (z x))⁻¹)) :
    Regular (fun x => act (a x) (z x)) := by
  have ht := regular_top ha hz
  have hi' := ChartRing.regular_inverse ht.matrix_det (fun x => admissible_iff.mp (h x)) hi
  have hit : Regular (fun x => (top (a x) (z x))⁻¹) := by
    simp only [inv_def]
    exact regular_matrix fun i j => hi'.mul (ht.matrix_adjugate.matrix_apply i j)
  exact ((regular_bottom ha hz).matrix_mul hit).neg

theorem regular_act [Affine X] (ha : Regular a) (hz : Regular z)
    (h : ∀ x, Admissible (a x) (z x)) :
    Regular (fun x => act (a x) (z x)) :=
  regular_act_of_den ha hz h ((regular_den ha hz).inv_of_ne_zero fun x =>
    admissible_den.mp (h x))

theorem zOpen_admissible (ha : Regular a) (hz : Regular z) :
    ZOpen {x | Admissible (a x) (z x)} := by
  simp only [admissible_den]
  exact (regular_den ha hz).zOpen_ne_zero

attribute [local instance high] Groups.zariski in
theorem zOpen_act (ha : Regular a) (hz : Regular z)
    {s : Set (Flag g R)} (hs : ZOpen s) :
    ZOpen {x | Admissible (a x) (z x) ∧ act (a x) (z x) ∈ s} := by
  simp only [admissible_den]
  let d := fun x => den (a x) (z x)
  let p := fun y : rabinowitsch d => y.val.1
  let f := fun x => act (a x) (z x)
  change ZOpen ({x | d x ≠ 0} ∩ f ⁻¹' s)
  have h : PrincipalChart p d := (regular_den ha hz).principalChart
  have hf : Regular (f ∘ p) :=
    regular_act_of_den (ha.comp h.regular) (hz.comp h.regular)
      (fun y => admissible_den.mpr (h.ne_zero y)) h.regular_inv
  rw [← h.range, Set.inter_comm, ← Set.image_preimage_eq_inter_range]
  exact h.isOpenEmbedding.isOpenMap _ (hs.preimage hf)

theorem zClosed_act [Affine R] {w : X → Flag g R} (ha : Regular a) (hz : Regular z) (hw : Regular w) :
    ZClosed {x | Admissible (a x) (z x) ∧ act (a x) (z x) = w x} := by
  simp only [act_graph]
  exact (regular_bottom ha hz).zClosed_eq (hw.matrix_mul (regular_top ha hz)).neg

theorem zClosed_fixes [Affine R] (ha : Regular a) (hz : Regular z) :
    ZClosed {x | Fixes (a x) (z x)} := zClosed_act ha hz hz

end OAI.NumberTheory.Transcendence.MixedTate.Jets.Flags
