module

public import OAI.NumberTheory.Langlands.Tensor.Price.Compare
public import OAI.NumberTheory.Langlands.Tensor.Price.Topology
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Integrability of scored prices

For fixed array with valid scores. Uses only that we have price laws
a.e., and unscored price is integrable.
-/

public section

open Filter MeasureTheory Set

namespace OAI.NumberTheory.Langlands.Tensor.Price

variable {X K α : Type} [Field K] [Finite α]
  {A : Format X α} {σ : α → ℝ}

private theorem add_le_coe_iff (x : WithBot ℝ) (y z : ℝ) :
    x + ↑y ≤ ↑z ↔ x ≤ ↑(z-y) := by
  cases x
  · simp
  · rw [← WithBot.coe_add, WithBot.coe_le_coe, WithBot.coe_le_coe, le_sub_iff_add_le]

private theorem unbot_eq (x : WithBot ℝ) (h : x ≠ ⊥) :
    ↑(x.unbotD 0) = x := by
  cases x
  · contradiction
  · rfl

variable [ScoreAPI]

theorem lowerSemicontinuous_score {s : Set (Price X K)} (hs : ∀ p ∈ s, ∃ τ, p.Law τ)
    (t : α → K) (hσ : A.LocalSum σ) :
    LowerSemicontinuous (fun p : s => (p.val.score A t σ).unbotD 0) := by
  rcases eq_or_ne t 0 with rfl | ht
  · have e (p : s) : p.val.score A 0 σ = ⊥ := by
      obtain ⟨_,hp⟩ := hs p.val p.property
      exact hp.score.bot_iff.mpr rfl
    simp_rw [e]
    exact lowerSemicontinuous_const
  intro p c hc
  obtain ⟨_, hp⟩ := hs p.val p.property
  have e (q : s) : ↑((q.val.score A t σ).unbotD 0) = q.val.score A t σ := by
    obtain ⟨_,hq⟩ := hs q.val q.property
    exact unbot_eq _ (hq.score.bot_iff.not.mpr ht)
  rw [gt_iff_lt, ← WithBot.coe_lt_coe, e, ← not_le, hp.score.sector_id t hσ] at hc
  push Not at hc
  obtain ⟨ι, _, _, j, hj⟩ := hc
  rw [← not_le, ← WithBot.coe_natCast, ← WithBot.coe_mul, add_le_coe_iff, not_le] at hj
  filter_upwards [((continuous_eval ..).comp continuous_subtype_val).continuousAt.eventually
    (lt_mem_nhds hj)] with q hq
  rw [gt_iff_lt, ← WithBot.coe_lt_coe, e, ← not_le]
  intro hbad
  obtain ⟨_, hq'⟩ := hs q.val q.property
  have := (hq'.score.sector_id t hσ _).mp hbad j
  rw [← WithBot.coe_natCast, ← WithBot.coe_mul, add_le_coe_iff] at this
  exact not_lt_of_ge this hq

variable {μ : Measure (Price X K)}

theorem aemeasurable_score (h : ∀ᵐ p ∂μ, ∃ τ, p.Law τ)
    (t : α → K) (hσ : A.LocalSum σ) :
    AEMeasurable (fun p => (p.score A t σ).unbotD 0) μ := by
  classical
  obtain ⟨s,hsub,hs,h0⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  have hall : ∀ p ∈ sᶜ, ∃ τ, p.Law τ :=
    fun _ hp => by_contradiction (fun e => hp (hsub e))
  refine ⟨_, (lowerSemicontinuous_score hall t hσ).measurable.dite
    (g := fun _ => 0) measurable_const hs.compl, ?_⟩
  filter_upwards [show ∀ᵐ p ∂μ, p ∈ sᶜ from ae_iff.mpr (by simpa)] with p hp
  rw [dite_eq_left hp]

/-- Integrability of scored prices for valid scores, given integrability of
the unscored price of the same tensor. -/
theorem integrable_score [IsFiniteMeasure μ] (h : ∀ᵐ p ∂μ, ∃ τ, p.Law τ)
    (t : α → K) (hσ : A.LocalSum σ)
    (he : Integrable (fun p => (p.eval A t).unbotD 0) μ) :
    Integrable (fun p => (p.score A t σ).unbotD 0) μ := by
  obtain ⟨M,hM⟩ := (finite_range (fun i => |σ i|)).bddAbove
  let r := max M 0
  have hr (i) : -r ≤ σ i ∧ σ i ≤ r :=
    abs_le.mp ((hM (mem_range_self i)).trans (le_max_left ..))
  refine (he.norm.add (integrable_const r)).mono'
    (aemeasurable_score h t hσ).aestronglyMeasurable ?_
  filter_upwards [h] with p hp
  obtain ⟨_, hp⟩ := hp
  change ‖(p.score A t σ).unbotD 0‖ ≤ ‖(p.eval A t).unbotD 0‖ + r
  rcases eq_or_ne t 0 with rfl | ht
  · rw [hp.score.bot_iff.mpr rfl, hp.bot_iff.mpr rfl]
    exact le_add_of_nonneg_right (le_max_right ..)
  have e := unbot_eq (p.eval A t) (hp.bot_iff.not.mpr ht)
  have es := unbot_eq (p.score A t σ) (hp.score.bot_iff.not.mpr ht)
  have he₁ := hp.score.mono (t := t) (σ := fun _ => 0) hσ r
    (fun i _ => neg_le_iff_add_nonneg.mp (hr i).1)
  have he₂ := hp.score.mono (t := t) (σ := σ) (A := A) (.const 0) r
    (fun i _ => (hr i).2.trans_eq (zero_add r).symm)
  rw [hp.score.const, WithBot.coe_zero, add_zero, ← e, ← es,
    ← WithBot.coe_add, WithBot.coe_le_coe] at he₁ he₂
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [neg_le_abs ((p.eval A t).unbotD 0)],
    he₂.trans (add_le_add (le_abs_self _) le_rfl)⟩

end OAI.NumberTheory.Langlands.Tensor.Price
