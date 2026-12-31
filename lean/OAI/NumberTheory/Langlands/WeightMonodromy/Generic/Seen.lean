module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Whole
public import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Depth
public import OAI.NumberTheory.Langlands.WeilHeight

/-!
# Generic divisibility: sampling a class function
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Generic

open _root_.Filter

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  {p : ℕ} [Fact p.Prime]

/-- An arithmetic Frobenius lift (any localization). -/
def Lift (v : FinPlace F) (g : AbsGal F) : Prop :=
  ∃ τ : AbsGal v.Comp, AbsGal.degree _ τ = Multiplicative.ofAdd 1 ∧
    ∃ x, x * v.loc.galMap τ * x⁻¹ = g

/-- The arithmetic hypothesis for generic divisibility.
The function `t` giving samples need only be relevant at degree-one
places v of S, with finitely many omissions. There it should give a
value of f at arithmetic Frobenius and lie in O_E[1/q] with
(logarithmic) height O(log q). -/
def Seen (σ : E →+* QpBar p) (f : AbsGal F → Cp p)
    (S : Set (FinPlace F)) (t : FinPlace F → E) : Prop :=
  ∃ C : ℝ, ∀ᶠ v in degreeOne F, v ∈ S →
    (∃ g, Lift v g ∧ algebraMap (QpBar p) (Cp p) (σ (t v)) = f g) ∧
    (∃ k : ℕ, IsIntegral ℤ ((v.p.val : E)^k * t v)) ∧
    weilHeight (t v) ≤ C * Real.log v.p.val

end OAI.NumberTheory.Langlands.WeightMonodromy.Generic
