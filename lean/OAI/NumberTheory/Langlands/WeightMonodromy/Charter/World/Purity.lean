module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.World
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Charter: statement of Weight–monodromy (A) -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Charter.World

open IntermediateField
set_option autoImplicit false

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]
variable (w : World p F)

/-- α an eigenvalue of g on grade j. -/
def GradeRoot (X : GaloisRep p F) (v : FinPlace F)
    (g : (w.s v).W) (j : ℤ) (α : QpBar p) : Prop :=
  ∃ x ∈ w.M X v j, x ∉ w.M X v (j-1) ∧
    (w.D X v).r.ρ g x - α • x ∈ w.M X v (j-1)

/-- Weight integral and absolute-value formula. -/
def Pure (X : GaloisRep p F) : Prop :=
  (∃ z : ℤ, w.weight X = z) ∧
    ∀ v g, 0 < (w.s v).deg g → ∀ j α, w.GradeRoot X v g j α →
      IsAlgebraic ℚ α ∧ ∀ γ : ℚ⟮α⟯ →+* ℂ,
        ‖γ (AdjoinSimple.gen ℚ α)‖ =
          (v.q : ℝ) ^ (((w.s v).deg g : ℝ) * ((w.weight X : ℝ) - j) / 2)

structure WeightMonodromyAndIntegrality : Prop where
  simple {X} : w.Geometric X → X.Simple → w.Pure X
  factors {X a} : w.Geometric X → w.OneWeight X a →
    w.Pure X ∧ (0 < X.dim → w.weight X = a)
  integrality {X} : w.Geometric X →
    ∀ a b : ℤ, (∀ τ, ∀ i ∈ w.ht X τ, a ≤ i ∧ i ≤ b) →
      ∀ v g, 0 < (w.s v).deg g → ∀ j α, w.GradeRoot X v g j α →
        α ≠ 0 ∧
        IsIntegral ℤ ((v.q : QpBar p) ^ (-(w.s v).deg g * a) * α) ∧
        IsIntegral ℤ ((v.q : QpBar p) ^ ((w.s v).deg g * b) / α)

end OAI.NumberTheory.Langlands.WeightMonodromy.Charter.World
