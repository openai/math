module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Random.API
public import OAI.NumberTheory.Langlands.Charges
public import OAI.NumberTheory.Langlands.Score.ScoreAffine
public import OAI.NumberTheory.Langlands.Degree.HNAlgebra
public import OAI.NumberTheory.Langlands.Degree.HN

/-! Asymptotic read comparisons for negative-gap charges. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

namespace Meter

open Random Filter
open scoped NNReal

variable {L ι : Type} [CompleteLattice L] [Ranked L] [CutOK L] [Fintype ι]
variable (θ : ι → ℝ≥0)

def tax (F : ι → L) := ∑ i, θ i • Degree.outsideCut (F i)

lemma tax_apply (F : ι → L) (x : L) :
    tax θ F x = ↑(-∑ i, (θ i : ℝ) * gap x (F i)) := by
  classical
  unfold tax
  induction Finset.univ (α:=ι) using Finset.induction_on with
  | empty => simp
  | @insert i _ h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h, Degree.add_apply,
      Degree.smul_apply, Degree.outsideCut_apply, ih, ← EReal.coe_mul,
      ← EReal.coe_add]
    congr 1; ring

lemma tilt_tax (F : ι → L) :
    tilt θ F = tax θ F + Degree.flat (load θ) := by
  ext x
  rw [Degree.add_apply, Degree.flat_apply, tilt_apply, tax_apply, ← EReal.coe_add]
  simp only [gap, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, load]
  congr 1
  ring

variable {T H : Type} [AddCommGroup T] {U : Filter (Draw T θ)}
variable {I : ℕ → Instrument T L H} {D : Degree L}
variable (h : Sampling θ U) (hi : Probes I D)
include h hi

lemma reads (F : ι → L) (t : ℝ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    let a := (D + tax θ F).hn.ge t
    ∀ᶠ d in U, ∀ w x, let b := (I d.n).read w (d.pin F) x
      (↑((I d.n).wt w) ≤ d.n^2 * (-t-δ) → gap b a ≤ ε) ∧
      (d.n^2 * (-t+δ) ≤ ↑((I d.n).wt w) → d.Free x → gap a b ≤ ε) := by
  intro a
  have ha : (D + tilt θ F).hn.ge (t + load θ) = a := by
    rw [tilt_tax, ← add_assoc, Degree.hn_add_flat, Score.ge_addConst, add_sub_cancel_right]
  have hr := h.reads hi F ((D + tilt θ F).opt_hn_ge (t+load θ)) hδ hε
  rw [ha] at hr
  filter_upwards [hr] with d hd w x
  rw [show (d.n : ℝ)^2 * (-t-δ) = target θ (t+load θ) d.n - d.n^2 * δ by unfold target; ring,
      show (d.n : ℝ)^2 * (-t+δ) = target θ (t+load θ) d.n + d.n^2 * δ by unfold target; ring]
  exact ⟨(hd w x).1, fun h h' => by rw [gap, inf_comm]; exact (hd w x).2 h h'⟩


end Meter
end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
