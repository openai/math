module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Charges
public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Arena

/-! Single-row and joint charges. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer
open scoped Classical BigOperators

variable {n S : Type}

@[simp] lemma row_zero (j : n) : row j (0 : S → ℝ) = 0 := by
  ext; simp [row]

lemma row_mono (j : n) : Monotone (row (S := S) j) := by
  intro s t h e
  unfold row
  split
  · exact h _
  · exact le_rfl

namespace Bow

variable {C : Ac} [Abel C] {L : Type} (z : Bow C L (n × S))

def part (j : n) : Bow C L S where
  toDesk := z.toDesk
  tag l s := z.tag l (row j s)

lemma part_zero (j : n) (l) : (z.part j).tag l 0 = z.tag l 0 := by
  change z.tag l _ = _
  rw [row_zero]

lemma part_refrain (j : n) : (z.part j).refrain = z.refrain :=
  congrArg (Desk.reed z.toDesk) (funext (part_zero z j))

variable [TauDepth C] {z} {H : ℝ}

lemma Valid.part (hz : z.Valid H) (j : n) : (z.part j).Valid H :=
  ⟨hz.unit, fun _ _ ↦ hz.killed .., fun _ _ _ h ↦ hz.anti _ (row_mono _ h)⟩

variable [Fintype L]

lemma base_part (z : Bow C L (n × S)) (j) (l) :
    (z.part j).base l = z.base l := by
  change z.cost ⊔ ((pred 0 l).sup fun i ↦ tail 0 (z.tag i (row j 0))) =
    z.cost ⊔ ((pred 0 l).sup fun i ↦ tail 0 (z.tag i 0))
  rw [row_zero]

variable [Measured C] [Fintype n] [Fintype S] {α : Type} [Fintype α] (c : Cells S α)

lemma Valid.part_weighted (hz : z.Valid H) (j : n) {w} (hw : 0 < w) :
    ∑ a, c.w a * (z.part j).third c w a ≤
      ∑ a, c.w (a j) * z.third (c.ensemble n) w a := by
  simp only [third, Finset.mul_expect, ← Finset.expect_sum_comm]
  refine Finset.expect_le_expect fun l _ ↦ ?_
  simp only [← mul_div_assoc, ← Finset.sum_div, base_part]
  apply div_le_div_of_nonneg_right _ (mul_pos hz.unit hw).le
  apply step_weighted
  · exact ((hz.part j).total c l).trans ((z.part_zero j l).trans (hz.total _ l).symm)
  · intro a
    apply hz.anti
    intro e
    change row j (c.s (a j)) e ≤ c.s (a e.1) e.2
    unfold row
    split
    · rename_i h; subst j; exact le_rfl
    · exact c.s_nonneg _ _

end Bow
end OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer
