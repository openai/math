module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Exchange
public import OAI.NumberTheory.Transcendence.CurvePeriods.Seed.ShapePrice
public import OAI.NumberTheory.Transcendence.CurvePeriods.Core.Pump
public import OAI.NumberTheory.Transcendence.CurvePeriods.Boost.Approx

/-!
# Bridge interface on raw stock

The stock here consists of a single scalar register with one dormant
bundle, not yet restricted and not tensored with other resources.
`BridgeStep` deforms it and requests arithmetic approximations on
the unit circle. For low models of the approximations:

* part of the stock is "cashed in", retaining only a passive resource,
  with a large saving on the price;
* part remains active, realized using the next scalar register and a
  budgeted passive resource.

Everything is stated in base variables. Thus on either side of the
bridge the scalar register must be transformed by its chart.

This is our variant of the Bridge Lemma (§i12, i17–18) adapted to
the dual obstruction approach and our descent organization.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

open Filter Pace Seed Shape

variable {L : ℕ} {n τ : Type} [Fintype n]

section
variable (p : Pace L) (s : ℕ) (Y : Type) [Fintype Y] (b : Bundle)

abbrev stockShape : Shape := (scalarShape p s).prod (b.shape p Y)

def stock : (stockShape p s Y b).Idx → MvPolynomial (Vars L) ℂ :=
  tmul (scalar p s) (MvPolynomial.C ∘ b.tensor p Y)

def regularCost : ℝ :=
  (b.shape p Y).gather + (L : ℝ) ^ 10

def thinCost : ℝ :=
  (b.shape p Y).gather + (scalarShape p s).gather - R L

variable (e : n ↪ Lane L)

/-- Low model after spending the dormant bundle. Both restrictions are
over the polynomial ring. -/
def LowModel (T : Matrix n n ℂ)
    (X : (stockShape p s Y b).Idx → MvPolynomial (Vars L) ℂ) : Prop :=
  ∃ reg thin, X = reg + thin ∧
    (∃ (S : Shape) (f : S.Idx → ℂ), Passive L f p.light (regularCost p Y b) ∧
      Res (tmul (pump e (fun _ ↦ T) ∘ scalar p (s + 1)) (MvPolynomial.C ∘ f)) reg) ∧
    (∃ (S : Shape) (f : S.Idx → ℂ), Passive L f p.light (thinCost p s Y b) ∧
      Res (MvPolynomial.C ∘ f) thin)

def BridgeStep (views : (qbar →+* ℂ) → τ → Prop)
    (hi : Matrix n n ℂ) (lo : τ → Matrix n n ℂ) : Prop :=
  Boost.Deform views (fun v ↦ LowModel p s Y b e (lo v))
    (lam L ^ 4 * p.N) ((m L : ℝ) ^ 20 * p.N)
    (pump e (fun _ ↦ hi) ∘ stock p s Y b)

end

/-- Bridge steps available throughout the descent. -/
def AdmitsBridge (Y : Type) [Fintype Y] (views : (qbar →+* ℂ) → τ → Prop)
    (hi : Matrix n n ℂ) (lo : τ → Matrix n n ℂ) : Prop :=
  ∀ᶠ L in atTop, ∀ᶠ p in fast L, ∀ s < depth L,
    ∃ b : Bundle, b.Small p ∧
      ∀ e : n ↪ Lane L, BridgeStep p s Y b e views hi lo

/-- The exchange-to-bridge theorem. -/
def SwapToBridge : Prop :=
  ∀ {n τ Y : Type} [Fintype n] [Fintype Y] [DecidableEq Y]
    {views : (qbar →+* ℂ) → τ → Prop} {hi : Matrix n n ℂ} {lo : τ → Matrix n n ℂ},
    AdmitsSwap Y views hi lo → AdmitsBridge Y views hi lo

end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge
