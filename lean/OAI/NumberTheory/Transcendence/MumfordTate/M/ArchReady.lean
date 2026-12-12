module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.Pre
public import OAI.NumberTheory.Transcendence.MumfordTate.M.Describes
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Reader
public import OAI.NumberTheory.Transcendence.Groups.BotTwist

/-!
# Archimedean completion statement

Given a weak premeasurement, we can find an adapted frame
and periods, including the cusp equality.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

open Betti Groups

local notation "s₀" => algebraMap ℚ ℂ

/-- A possible period of Tate(1). -/
structure PeriodFactor (τ : ℂ) : Prop where
  ne : τ ≠ 0
  eq (σ : GalC) : ((jumpGauge s₀ σ).chi)⁻¹ = τ⁻¹ * σ τ

/-- Adapted frame and periods. -/
structure Setup.Capsule [StiffGeometry] (S : Setup) (τ : ℂ) where
  e : S.AffFrame
  A : S.ComparisonData
  d : S.Describes e A
  H : S.P.Complete A (τ⁻¹ ^ S.r) (S.series e)

class ArchReady : Prop where
  periodFactor : ∃ τ, PeriodFactor τ
  get [StiffGeometry] {S : Setup} {p : Nat.Primes} (w : S.Weak p)
    {τ} (ht : PeriodFactor τ) : Nonempty (S.Capsule τ)

lemma periodFactor_of_reads {I : Type*} {R : FrameRule ⊥ I} {t : RSys ⊥ I Unit}
    (h : RSys.Reads (R.reader s₀) (GSys.tate s₀) t) :
    PeriodFactor (gl1 t.P).val := by
  refine ⟨Units.ne_zero _, fun σ => ?_⟩
  have e : (GSys.tate s₀).T (jumpGauge s₀ σ) = t.jump σ := h.read (.inr ⟨σ, .bot σ⟩)
  rw [← GSys.tate_gl1, e, RSys.jump, map_mul, map_inv, Units.val_mul,
    Units.val_inv_eq_inv_val]
  rfl

end OAI.NumberTheory.Transcendence.MumfordTate.M
