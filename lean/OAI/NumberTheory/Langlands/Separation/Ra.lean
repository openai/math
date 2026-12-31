module

public import OAI.NumberTheory.Langlands.RaWidth
import OAI.NumberTheory.Langlands.RademacherWidth
import OAI.NumberTheory.Langlands.Score.NormalizedBounds

/-!
# Rademacher comparison via Gaussian sandwich
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Separation

open Probability.Langlands

open Score GaussianRows Filter _root_.Topology
open scoped BigOperators

variable {S A : Type} [Fintype A]

private def rows (x : S → A → ℝ) : GaussianRows S := ⟨A,x⟩

set_option backward.isDefEq.respectTransparency.types false in
private theorem ra_eq {C : Ac} [Abel C] [Measured C] [LengthComplete C]
    [Fintype S] {X : S → C} [DecidableEq A]
    (F : Score (Sb (bipro X))) (x : S → A → ℝ) :
    F.raWidth x = F.rwidth (rows x) 1 := by
  have h (b : A → Bool) : raCharge x b = (rows x).draw (signed b 1) := by
    funext i
    simp [raCharge, bipolar, draw, signed, rows, mul_comm]
    rfl
  simp only [raWidth, rwidth, h]
  congr 2
  exact Subsingleton.elim _ _

public theorem hasRaCompare : HasRaCompare where
  compare ε he := by
    have pos := absMean_pos
    have lim : Tendsto (fun T : ℝ => M8 / T^3) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
    obtain ⟨T,hT,ht⟩ := ((eventually_gt_atTop (0:ℝ)).and
      (lim.eventually (ge_mem_nhds (by positivity : 0 < absMean * ε / 4)))).exists
    change M8 / T^3 ≤ _ at ht
    refine ⟨(absMean * ε / 2) / T, by positivity, ?_⟩
    intro C _ _ _ S _ X F A B _ _ _ _ x y hf hv hinc hx
    rw [ra_eq] at hx ⊢
    have h₁ : absMean * ε ≤ F.gwidth (rows y) :=
      ((mul_le_mul_of_nonneg_left hx pos.le).trans (mul_rwidth_le_gwidth _ hf.l2)).trans
        (gwidth_mono hf.l2 hinc)
    have h₂ := gwidth_le_rwidth (rows y) hf.l2 hT zero_le_one
      (fun i => by rw [one_pow]; exact hv i)
    rw [one_mul] at h₂
    have hn : 0 ≤ M8 / T^3 := div_nonneg M8_nonneg (by positivity)
    rw [div_le_iff₀ hT]
    linarith [mul_le_mul_of_nonneg_left (hf.nd2_zero_le zero_le_one) hn]

end OAI.NumberTheory.Langlands.Separation
