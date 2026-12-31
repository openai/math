module

public import OAI.NumberTheory.Langlands.LMS.CloseShadow
public import OAI.Geometry.Langlands.BTDilations

/-! Deterministic observables when comparing to a pure system. -/

public section
namespace OAI.NumberTheory.Langlands.LMS
open _root_.Filter MeasureTheory

variable {C : Ac} [Tensor C] [Rows C] {S T : LMS C}
  {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} {ν : Measure Ξ}

theorem TwinLaw.Match.ae_of_const {m : TwinLaw μ ν}
    {f : Ω → ℝ} {r : ℝ} (h : m.Match f (fun _ => r)) :
    ∀ᵐ ω ∂μ, f ω = r := by
  have e := (m.mass (h (measurableSet_singleton r).compl)).2.2
  change μ {ω | f ω ≠ r} = ν {_ω | r ≠ r} at e
  simpa only [ae_iff, ne_eq, not_true_eq_false, Set.ofPred_false, measure_empty] using e

variable [IsProbabilityMeasure μ] {L : Ω → LMS C}

@[expose] def constantDisintegration (S : LMS C) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    S.Disintegration μ (fun _ => S) where
  rep x _ := x
  integrable_dist_sq _ _ := integrable_const _
  integral_dist_sq _ _ := by simp
  rep_zero _ := Eventually.of_forall fun _ => rfl
  rep_shift _ _ := Eventually.of_forall fun _ => rfl
  rep_act _ _ := Eventually.of_forall fun _ => rfl
  rep_sum _ _ _ := Eventually.of_forall fun _ => rfl
  rep_mul _ _ := Eventually.of_forall fun _ => rfl
  rep_sup _ _ := Eventually.of_forall fun _ => rfl
  rep_inf _ _ := Eventually.of_forall fun _ => rfl

namespace Rel.Isometric
variable {R : S.Rel T} (h : R.Isometric)
  [T.Pure] [∀ ω, (L ω).Pure]
  (d : S.Disintegration μ L)
  {A : Row C} {x x' : S A} {y y' : T A}
include h

theorem ae_dist (hx : R.has x y) (hx' : R.has x' y') :
    ∀ᵐ ω ∂μ, dist (d.rep x ω) (d.rep x' ω) = dist y y' := by
  obtain ⟨j⟩ := exists_jointLaw d (constantDisintegration T μ) h
  exact (j.match_dist hx hx').ae_of_const

theorem ae_pairing (hx : R.has x y) (hx' : R.has x' y') :
    ∀ᵐ ω ∂μ, pairing (d.rep x ω) (d.rep x' ω) = pairing y y' := by
  filter_upwards [h.ae_dist d hx hx', h.ae_dist d hx (R.zero A),
    h.ae_dist d hx' (R.zero A), d.rep_zero A] with ω hm h₁ h₂ h₀
  rw [h₀] at h₁ h₂
  simp only [pairing, hm, h₁, h₂]
