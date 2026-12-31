module

public import OAI.NumberTheory.Langlands.IsWeilTest.WeilTestDefs
public import OAI.NumberTheory.Langlands.Oscillation
import OAI.NumberTheory.Langlands.Inverts
import OAI.NumberTheory.Langlands.WeilTest

public section

open Complex

namespace OAI.NumberTheory.Langlands

open Analysis.Langlands

lemma IsWeilTest.inverts_vertical {f} (hf : IsWeilTest f) (σ : ℝ) :
    Inverts (fun x ↦ exp (σ*x) * f x) (fun t ↦ laplace f (σ+I*t)) := by
  simp_rw [laplace_vertical]
  apply inverts_angFT (hf.laplaceIntegrable _)
  · have := hf.continuous; fun_prop
  · simpa only [laplace_vertical, smul_eq_mul] using hf.integrable_norm_laplace_mul_log σ

lemma IsWeilTest.inverts {f} (hf : IsWeilTest f) : Inverts f (angFT f) := by
  change Inverts f (fun t ↦ laplace f (I*t))
  simpa using hf.inverts_vertical 0

end OAI.NumberTheory.Langlands
