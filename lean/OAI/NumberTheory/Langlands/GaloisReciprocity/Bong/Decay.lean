module

public import OAI.NumberTheory.Langlands.PNT.HasPrimeLaw.Windows
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Fixed scale and interval estimates -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Bong

open PNT Filter

open Real

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Both estimates. Windows are in log-coordinates. -/
structure Estimates (S : Size ι) (w : ι → E) (d : E) : Prop where
  sharp : HasSharpPNT S w d
  sums : ∃ C > 0, ∀ X : ℝ, 1 ≤ X → ‖S.theta w X - X • d‖ ≤ C * X ^ (3/4 : ℝ)
  interval : ∃ C > 0, ∀ {a b s}, Window a b s → 0 ≤ a →
    ‖S.mass w s - (b-a) • d‖ ≤ C * exp (-a/4)

private lemma decay {c t : ℝ} (ht : 0 ≤ t) :
    Rate.sharp.decay c t ≤ 64 * exp (-t/4) := by
  change exp (-t/2) * (1+t)^2 ≤ _
  have h : 1+t ≤ 8 * exp (t/8) := by linarith [add_one_le_exp (t/8)]
  calc
    _ ≤ exp (-t/2) * (8 * exp (t/8))^2 := by gcongr
    _ = 64 * exp (-t/2 + t/8 + t/8) := by rw [exp_add, exp_add]; ring
    _ = _ := by ring_nf


theorem estimates [CompleteSpace E] {S : Size ι} {w : ι → E} {d : E}
    (h : HasSharpPNT S w d) : Estimates S w d := by
  refine ⟨h, ?_, ?_⟩
  · obtain ⟨_, _, C, hC, hs⟩ := h
    refine ⟨64 * C, by positivity, fun X hX => (hs X hX).trans ?_⟩
    have hx : 0 < X := by positivity
    refine (mul_le_mul_of_nonneg_left (decay (log_nonneg hX)) (by positivity)).trans_eq ?_
    rw [rpow_def_of_pos hx, show log X * (3/4) = log X + -log X/4 by ring, exp_add, exp_log hx]
    ring
  · obtain ⟨_, _, C, hC, hs⟩ := h.mass_bound
    refine ⟨C * 64, by positivity, fun hs' ha => (hs hs' ha).trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (decay ha) hC.le

end OAI.NumberTheory.Langlands.GaloisReciprocity.Bong

