module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Temperature
public import OAI.NumberTheory.Langlands.LatticeModifications.Hum.Gift

/-!
# Bows: a powered gift for a heating pair

For one context and parameter on a real positive height `w` (one
epoch). The measure budget divided by factorial, multiplied by
`parameter aperture ^ dimension`, is denoted by μ; the ratio of
context to parameter aperture is C.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Register

open Filter Mirror Epic
open scoped Ac ENNReal

variable {I : Type} {U : UFrame I} {g : I → Gear}
variable {X Y Z : Wire g} {S : Type*}
variable (p : Register U g S X) (q : Register U g S Y) (r : Register U g S Z)

abbrev band (cap base : Plate g X) : Hum.Sleeve X := ⟨p.money.unit, cap, base⟩

def Tip (f : Pair X Y Z) (a a' b c : S → ℝ) (t e : ℝ) : Prop :=
  ∀ {A A' B C}, p.Full a A → p.Full a' A' → q.Full b B → r.Full c C →
    Hum.Gift U (fun _ : Unit => f) (fun _ => p.band A A') (fun _ => q.band B ⊥) (r.band ⊤ C)
      (.ofReal t) (.ofReal e)

/-- For each tolerance e and reference bound u, a tip applies when
the parameter spends its budget μ, allowing additive shortfall
relative to u at a tighter tolerance d e.

Costs a,a' on context, b,b' on parameter, c the raised output cost.
-/
def Bows (f : Pair X Y Z) (n : ℕ) (a a' b b' c : S → ℝ)
    (w C μ : ℝ) (d : ℝ → ℝ) : Prop :=
  ∀ e u : ℝ, 0 < e → 0 < u → μ ≤ u →
    w * (μ - d e * u) ≤ q.crate.value b' - q.crate.value b →
      p.Tip q r f a a' b c (d e * w * u) (e * w * u * C ^ n)

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Register
