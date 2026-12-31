module

public import OAI.NumberTheory.Langlands.Harmonic.Basic
public import OAI.NumberTheory.Langlands.HilbRep.TensorFin
public import OAI.NumberTheory.Langlands.HilbRep.Flow
public import OAI.NumberTheory.Langlands.HilbRep.HarmonicAverage

/-!
# Paper 2: flow with coefficients
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Analysis.Langlands

open TimeGroup

variable {K : Type*} [Group K] [TopologicalSpace K]

namespace HilbRep

variable (V : HilbRep (TimeGroup K))

/-- Twist by the left character with exponent `s`. -/
abbrev timeTwist (s : ℂ) : HilbRep (TimeGroup K) where
  V := V
  ρ := {
    toFun := fun z => timeExp s z.1 • V.ρ z
    map_one' := by simp
    map_mul' := by intros; simp [smul_smul, mul_comm] }
  continuous_ρ x := ((timeExp s).continuous.comp continuous_fst).smul (V.continuous_ρ x)

lemma timeTwist_ρ (s : ℂ) (z : TimeGroup K) :
    (V.timeTwist s).ρ z = timeExp s z.1 • V.ρ z := rfl

end HilbRep

namespace Harmonic

open HilbRep

variable (H : Harmonic K)

/-- Normalized action underlying grade `d`. -/
abbrev base : Fin 3 → HilbRep (TimeGroup K)
  | 0 => trivial _
  | 1 => H.toHilbRep
  | 2 => trivial _

variable (d : Fin 3)

lemma base_unitary : (H.base d).Unitary := by
  match d with
  | 0 | 2 => exact trivial_unitary
  | 1 => exact H.unitary

abbrev weight : ℝ := d.val / (2 : ℝ)

/-- Space in grade `d` with the left action (pullback by inverse). -/
abbrev grade : HilbRep (TimeGroup K) :=
  (H.base d).timeTwist (-(weight d : ℂ))
lemma grade_pull (z : TimeGroup K) :
    (H.grade d).ρ z⁻¹ = timeExp (weight d) z.1 • (H.base d).ρ z⁻¹ := by
  have h : timeExp (-(weight d : ℂ)) (z⁻¹).1 = timeExp (weight d) z.1 := by simp [timeExp_apply]
  rw [← h]; rfl

lemma grade_zero_pull (z : TimeGroup K) (c : ℂ) :
    (H.grade 0).ρ z⁻¹ c = c := by
  rw [grade_pull]
  simp [weight, timeExp_apply]

lemma grade_one_pull (z : TimeGroup K) :
    (H.grade 1).ρ z⁻¹ = H.pull z := by
  rw [grade_pull]
  simp [pull, weight, base, timeExp_apply, div_eq_mul_inv, mul_comm]

lemma grade_two_pull (z : TimeGroup K) (c : ℂ) :
    (H.grade 2).ρ z⁻¹ c = (Real.exp z.1.toAdd : ℂ) * c := by
  rw [grade_pull]
  norm_num [weight, timeExp_apply]

variable (B : OpenSubgroup K) (E : HilbRep (TimeGroup B)) [FiniteDimensional ℂ E]

/-- Before taking invariants: the graded piece with coefficients. -/
abbrev coeff : HilbRep (TimeGroup B) :=
  ((H.grade d).resTime B).tensorFin E

/-- The flow with coefficients. Carrier: the space on the field curve. -/
abbrev flow : HilbRep (Multiplicative ℝ) :=
  (H.coeff d B E).flow

abbrev unitCoeff : HilbRep (TimeGroup B) :=
  ((H.base d).resTime B).tensorFin E

lemma coeff_ρ (z : TimeGroup B) :
    (H.coeff d B E).ρ z =
      TensorProduct.mapL ((H.grade d).ρ (incl B z)) (E.ρ z) := rfl

lemma coeff_pull (z : TimeGroup B) :
    (H.coeff d B E).ρ z⁻¹ = timeExp (weight d) z.1 • (H.unitCoeff d B E).ρ z⁻¹ := by
  rw [coeff_ρ, map_inv, grade_pull, TensorProduct.mapL_smul_left, ← map_inv]
  rfl

lemma unitCoeff_unitary (hu : E.Unitary) : (H.unitCoeff d B E).Unitary :=
  Unitary.tensorFin (π := (H.base d).resTime B) (fun z => H.base_unitary d (incl B z)) hu

lemma norm_coeff_pull (hu : E.Unitary) (z : TimeGroup B) (v) :
    ‖(H.coeff d B E).ρ z⁻¹ v‖ = Real.exp (weight d * z.1.toAdd) * ‖v‖ := by
  rw [coeff_pull, smul_apply, norm_smul, H.unitCoeff_unitary d B E hu]
  simp [timeExp_apply, Complex.norm_exp]

lemma flow_hasWeight (hu : E.Unitary) : (H.flow d B E).HasWeight (weight d) := by
  intro x v
  change ‖((H.coeff d B E).flow.ρ (x, 1).1 v).1‖ = _
  rw [(H.coeff d B E).flow_eq (x, 1), H.norm_coeff_pull d B E hu]
  rfl

lemma twistCoeff_ρ (s : ℂ) (z : TimeGroup B) :
    (H.coeff d B (E.timeTwist s)).ρ z =
      timeExp s z.1 • (H.coeff d B E).ρ z := by
  rw [coeff_ρ, E.timeTwist_ρ, TensorProduct.mapL_smul_right]
  rfl

/-- Exponent space = all-motion invariants with the coefficient twisted.

P2, fc:flow:exponent. No unitarity needed in this statement. -/
lemma exponent_eq_orbifold (s : ℂ) :
    (H.coeff d B E).subexp s = (H.coeff d B (E.timeTwist s)).orbifold := by
  ext v
  rw [mem_subexp, mem_orbifold]
  constructor
  · intro h z
    have hz := h z⁻¹
    rw [inv_inv] at hz
    rw [twistCoeff_ρ, smul_apply, hz, smul_smul, ← map_mul, Prod.fst_inv, mul_inv_cancel,
      map_one, one_smul]
  · intro h z
    conv_rhs => rw [← h z⁻¹]
    rw [twistCoeff_ρ, smul_apply, smul_smul, ← map_mul, Prod.fst_inv, mul_inv_cancel,
      map_one, one_smul]

end Harmonic

end OAI.NumberTheory.Langlands
