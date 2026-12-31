module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Freq
public import OAI.NumberTheory.Langlands.TimeGroup.Cylinder
public import OAI.NumberTheory.Langlands.TimeGroup.Lambda
public import OAI.NumberTheory.Langlands.FiniteOffOne

/-!
# Compatibility of wave data
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wave

variable {K G : Type*} [Group K] [TopologicalSpace K] [MeasurableSpace K]
    [Group G] [TopologicalSpace G] [MeasurableSpace G]

/-- Push of waves along a straight transition. Only specified values count. -/
structure Push (π : K →ₜ* G) [Wave K] [Wave G] : Prop where
  dist_eq {f : TimeGroup G → ℂ} :
    TimeGroup.CylTest f → L K (f ∘ TimeGroup.map π) = L G f
  omega_eq : mapOffOne (TimeGroup.map π) (omega K) = omega G
  lambda_eq : mapOffOne (TimeGroup.map π) (TimeGroup.lambda (omega K)) =
    TimeGroup.lambda (omega G)
  freq_eq (ρ : UDual K) (σ : UDual G) :
    (∀ k, ρ.char k = σ.char (π k)) → freq ρ = freq σ

/-- Explicit data version. -/
abbrev Pushes (w : Wave K) (v : Wave G) (π : K →ₜ* G) :=
  @Push K G _ _ _ _ _ _ π w v

end OAI.NumberTheory.Langlands.FundamentalCurve.Wave
