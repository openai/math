module

public import OAI.NumberTheory.Langlands.Ainf
public import OAI.NumberTheory.Langlands.BallField

import OAI.NumberTheory.Langlands.Tilt.Promotion
import OAI.ArithmeticGeometry.Langlands.PadicAlg.Binomial

/-!
# Residue fields of tilts
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Tilt

open ArithmeticGeometry.Langlands

variable {p : ℕ} [Fact p.Prime]
variable {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K]
  [IsUltrametricDist K] [CompleteSpace K]

private def residueInt : unitBall (Tilt p K) →+* resField K where
  toFun x := unitBall.residue K (sharpInt x)
  map_zero' := by rw [map_zero, map_zero]
  map_one' := by rw [map_one, map_one]
  map_mul' x y := by rw [map_mul, map_mul]
  map_add' x y := by
    rw [← map_add, ← sub_eq_zero, ← map_sub, unitBall.residue_eq_zero]
    exact (norm_sharp_add_sub_le x.val y.val).trans_lt
      ((mul_le_of_le_one_right (PadicAlg.inv_pos_real p).le (max_le x.2 y.2)).trans_lt
        (PadicAlg.pinv_lt_one p))

private lemma ker_le :
    RingHom.ker (unitBall.residue (Tilt p K)) ≤ RingHom.ker residueInt := by
  intro x hx
  rw [RingHom.mem_ker, unitBall.residue_eq_zero] at hx
  rw [RingHom.mem_ker]
  change unitBall.residue K (sharpInt x) = 0
  rw [unitBall.residue_eq_zero]
  exact (norm_sharp x.val).trans_lt hx

public section

variable (p K)

/-- Embedding of residue fields induced by sharp. -/
def resSharp : resField (Tilt p K) →+* resField K :=
  RingHom.liftOfSurjective _ (unitBall.residue_surjective _) ⟨residueInt, ker_le⟩

variable {p K}

@[simp] lemma resSharp_residue (x : unitBall (Tilt p K)) :
    resSharp p K (unitBall.residue _ x) = unitBall.residue K (sharpInt x) := by
  rw [resSharp, RingHom.liftOfSurjective_comp_apply]
  rfl

lemma surjective_resSharp [Perfectoid p K] : Function.Surjective (resSharp p K) := by
  intro x
  obtain ⟨a,rfl⟩ := unitBall.residue_surjective K x
  obtain ⟨b,hb⟩ := exists_sharp_approx p a
  refine ⟨unitBall.residue _ b, ?_⟩
  rw [resSharp_residue, ← sub_eq_zero, ← map_sub, unitBall.residue_eq_zero]
  exact hb.trans_lt (PadicAlg.pinv_lt_one p)

end
end OAI.NumberTheory.Langlands.Tilt
