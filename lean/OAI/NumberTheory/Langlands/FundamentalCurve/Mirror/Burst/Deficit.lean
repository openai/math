module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Burst.BurstBasic
public import OAI.NumberTheory.Langlands.Recording.Layers.LayersTotal

/-!
# Burst capacity deficit under grading

Telescope the coefficient span filtration starting at the pre-tests,
rather than proving the coefficient filtrations themselves give
gradings. Thus no balance or validity assumption is needed here.
-/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Burst
open Recording
open scoped Ac

variable {τ : Type*} {C : Ac} [Abel C] [Measured C] [LengthComplete C]
  {X : C} {Z : Type} [Fintype Z] [LinearOrder Z]
  {d : ℕ} {n : Z → ℕ}

/-- Total capacity deficit of the output is bounded by the input deficit. -/
theorem deficit {P : Layers X Z} {p : Burst τ X d}
    {b : ∀ z, Burst τ (P.obj z) (n z)}
    (h : ∀ z, p.Lifts (b z) (P.inc z) (P.read z)) (U : Sb X) :
    ∑ z, (len C (copies (Fin (n z)) (P.obj z)) - (b z).cap (P.cut z U)) ≤
    len C (copies (Fin d) X) - p.cap U := by
  choose c w hw using fun z => lifts_iff.mp (h z)
  let Q : Layers (copies (Fin d) X) Z := ⟨_, _, c, fun _ => aid _⟩
  let F (s) := Q.span s ⊔ p.tests U
  have follow (s) (t) : F s ≤ (p.eval t).pull (U ⊔ P.span s) := by
    refine sup_le ((Q.span_le ..).mpr fun z hz => ?_) ?_
    · change (c z).range ≤ _
      rw [← Mor.push_le_iff, ← Mor.range_seq, ← (hw z t).2, Mor.range_seq]
      refine le_trans ?_ (le_trans ((P.span_le ..).mp le_rfl z hz) le_sup_right)
      rw [← Mor.push_top (P.inc z)]
      exact (P.inc z).push_mono le_top
    · exact le_trans (iInf_le _ t) ((p.eval t).pull_mono le_sup_left)
  have incl (z) : (c z).pull (F (Set.Iio z)) ≤ (b z).tests (P.cut z U) := by
    refine le_iInf fun t => ?_
    apply le_trans ((c z).pull_mono (follow _ t))
    rw [← Mor.seq_pull, ← (hw z t).2, ← (hw z t).1, Mor.seq_pull, Mor.seq_pull]
    exact (w z t).pull_mono (Mor.push_le_iff.mp le_rfl)
  let Δ (z) := gap (c z).range (F (Set.Iio z))
  have total : ∑ z, Δ z = rk (F Set.univ) - p.cap U := by
    apply Layers.Valid.telescope (fun s => rk (F s) - p.cap U)
    · simp [F, cap]
    · intro z
      have eq : F (Set.Iic z) = (c z).range ⊔ F (Set.Iio z) := by
        unfold F; rw [Q.span_Iic, sup_assoc]
      dsimp only [Δ]
      rw [eq, gap_eq]
      abel
  suffices _ ≤ ∑ z, Δ z from this.trans (by
    rw [total]
    exact sub_le_sub_right ((len C).sb_le _) _)
  refine Finset.sum_le_sum fun z _ => ?_
  dsimp only [Δ]
  rw [← Mor.push_top, Mor.gap_gc, gap, top_inf_eq, Sb.rk_top]
  exact sub_le_sub_left ((len C).sb_mono (incl z)) _

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Burst
