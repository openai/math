module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Chains
public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Sheets
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.OrderedFiltrations

/-!
# Pointing

A whole-sheet convenience form for *Arithmetic estimates* §7.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits

open Filter Matrix MarkedSystems FlagInterpolation ReturnBounds

structure Span (α lo hi : ℝ) : Prop where
  pos : 0 < α
  lower : max (7/10) ((1+α)/2) < lo
  lt : lo < hi
  upper : hi < 1

def ceiling (η : ℝ → ℝ) (hi : ℝ) (a : ℕ) : ℝ :=
  (3 - η hi) / (2 * η hi) * (a : ℝ)

def Positive (η : ℝ → ℝ) : Prop :=
  ∀ x, 7/10 < x → x < 1 → 0 < η x

variable {H : Hall} {I : Type} [Fintype I] [DecidableEq I]

/-- Fine sheet returns for some strictly smaller exponent. -/
structure Fine (s : ℕ → Slip H) (k : ℕ → ℝ) (α : ℝ) : Prop where
  growth : Tendsto k atTop atTop
  closing : Closing s
  cost : ∃ α₀ < α, ∃ (τ : Type) (_ : Fintype τ) (g : τ → H.A),
    Algebra.adjoin H.E (Set.range g) = ⊤ ∧
      ∀ᶠ n in atTop, (s n).port.Offers (s n).pass g (FineCost (k n) α₀)

structure Sites (X : H.Mark → Groups.MHS I) (F : H.Mark → Tape ℂ I)
    {S : ℕ → Type} (mark : ∀ n, S n → H.Mark) (J : ∀ n, S n → Tape ℂ I)
    (k : ℕ → ℝ) (lo : ℝ) (a : ℕ) (r : ℕ → Reed I) : Prop where
  soft : ∃ γ < lo, ∃ C : ℝ, ∀ᶠ n in atTop, ∀ s : S n,
    (r n).Soft a (Real.exp (C * k n ^ γ)) (X (mark n s)) (J n s)
  precise (C : ℝ) : ∀ᶠ n in atTop, ∀ s : S n, near (Real.exp (-C * k n)) (F (mark n s)) (J n s)

/-- Convenience form with site hypotheses on the whole sheet. -/
structure Pointing (η : ℝ → ℝ) (X : HodgeSystem 2 H I) (F : H.Mark → Tape ℂ I) : Prop where
  integral : X.toArithmeticSystem.Integral
  mean {s : ℕ → Slip H} {k : ℕ → ℝ} {α lo hi : ℝ} (span : Span α lo hi)
    (fine : Fine s k α)
    {r : ℕ → Reed I} (plays : Plays k r (fun n => Gamma X.toArithmeticSystem (s n).pass))
    {J : ∀ n, (s n).port.disk → Tape ℂ I}
    {a : ℕ} (sites : Sites X.fiber F (fun n z => (s n).mark z.val) J k lo a r) :
      ∀ᶠ n in atTop, ∃ z, ((r n).h (J n z) : ℝ) / (r n).q ≤ ceiling η hi a

def WAdapted (W : ℤ → Submodule ℂ (I → ℂ)) : Prop :=
  ∃ wt : I → ℤ, ∀ k v, v ∈ W k ↔ ∀ i, k < wt i → v i = 0

def WeightedRequest {K : IntermediateField ℚ ℂ} (Q : Request K I) : Prop :=
  WAdapted (Q.X.P.fiber Q.X.D.zero).W

/-- Application-friendly statement. One η₀(β₊) works for all requests. -/
structure PointingSpread (η : ℝ → ℝ) : Prop where
  positive : Positive η
  spread {K : IntermediateField ℚ ℂ} [IsAlgClosed K]
    {I : Type} [Fintype I] [DecidableEq I] (Q : Request K I) (v : Q.Valid) (w : WeightedRequest Q) :
    ∀ᶠ D in atTop, Nonempty (Q.Fill D) ∧ ∀ g : Q.Fill D,
      Pointing η g.panel.toHodgeSystem g.active

def ExistsPointingSpread : Prop := ∃ η, PointingSpread η

end OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits
