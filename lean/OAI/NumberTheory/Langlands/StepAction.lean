module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HeightAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Steps.Gaussian
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Step action on height spaces

Interface for extending locally constant rational actions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.RatPSD

open FundamentalCurve Forms CategoryTheory

variable {k : Type} [Field k] [Points k] {R S : CommAlgCat.{0} k}

/-- Norm bound on locally constant action. -/
def IsLCQ (q : RatPSD (Phi R)) : Prop :=
  ∀ (c : LCQ R) p, q (c • p) ≤ ‖c‖ ^ 2 * q p

lemma IsLCQ.comp (f : R ⟶ S) {t : RatPSD (Phi S)} (ht : IsLCQ t) :
    IsLCQ (t.comp (Phi.map f)) := by
  intro c p
  change t (Phi.map f (c • p)) ≤ _ * t (Phi.map f p)
  rw [Phi.map_lcq_smul]
  refine (ht _ _).trans (mul_le_mul_of_nonneg_right ?_ (t.nonneg _))
  exact pow_le_pow_left₀ (_root_.norm_nonneg _) (LCQ.norm_map_le _ _) _

/-- Extension action interface. -/
class StepAction : Prop where
  exists_action {k : Type} [Field k] [Points k] {R : CommAlgCat.{0} k}
    {q : RatPSD (Phi R)} [q.TurnInvariant] :
    q.IsLCQ → ∃ a : Steps (PrimeSpectrum R) →⋆ₐ[ℂ] q.H →L[ℂ] q.H,
      Continuous a ∧ ∀ c p, a (Steps.ofLCQ c) (q.of p) = q.of (c • p)

variable [StepAction] {q : RatPSD (Phi R)} [q.TurnInvariant]

namespace IsLCQ

/-- Step function action. -/
@[no_expose] def action (h : q.IsLCQ) :
    Steps (PrimeSpectrum R) →⋆ₐ[ℂ] q.H →L[ℂ] q.H :=
  (StepAction.exists_action h).choose

lemma continuous_action (h : q.IsLCQ) : Continuous h.action :=
  (StepAction.exists_action h).choose_spec.1

lemma action_ofLCQ (h : q.IsLCQ) (c p) :
    h.action (Steps.ofLCQ c) (q.of p) = q.of (c • p) :=
  (StepAction.exists_action h).choose_spec.2 c p

lemma action_map (f : R ⟶ S) {t : RatPSD (Phi S)} [t.TurnInvariant]
    (h : q.IsLCQ) (ht : t.IsLCQ)
    {L : q.H →L[ℂ] t.H} (hf : ∀ p, L (q.of p) = t.of (Phi.map f p)) (c x) :
    L (h.action c x) =
      ht.action (Steps.map ⟨_,PrimeSpectrum.continuous_comap f.hom⟩ c) (L x) := by
  induction x using q.denseRange_of.induction_on with
  | hp => refine isClosed_eq ?_ ?_ <;> fun_prop
  | ih p =>
    have hc : Continuous h.action := h.continuous_action
    have hc' : Continuous ht.action := ht.continuous_action
    induction c using Steps.dense_gauss.induction_on with
    | hp =>
      refine isClosed_eq ?_ ?_
      · exact L.continuous.comp (hc.clm_apply continuous_const)
      · exact (hc'.comp (Steps.continuous_map _)).clm_apply continuous_const
    | ih z =>
      simp [Steps.gauss, Steps.ofLCQ_natural, action_ofLCQ, hf, Phi.map_lcq_smul]

end IsLCQ
end OAI.NumberTheory.Langlands.RatPSD

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Price

open Forms

lemma q_isLCQ {k : Type} [Field k] [Points k] [Points.HeightAPI k]
    {R : CommAlgCat.{0} k} (a : Price k R) (h : ManyUnits k R) :
    (a.q (R := R)).IsLCQ := a.q_lcq_le h
