module

public import OAI.NumberTheory.Langlands.MGL.AdelicBasic

/-!
# Factored functions on adelic GL
-/

@[expose] public section

open Filter

namespace OAI.NumberTheory.Langlands.RS

variable {n : ℕ} {F : Type} [Field F] [NumberField F]
  (W : MGL n (Adele F) → ℂ) (w : ∀ v : Place F, MGL n v.Comp → ℂ) (c : ℂ)

/-- The global function factors as a constant times a restricted product.
The scalar may be zero. -/
structure Factored : Prop where
  continuous (v) : Continuous (w v)
  normalized : ∀ᶠ v : Place F in cofinite, ∀ g ∈ MGL.maxK n v.Comp, w v g = 1
  eq (g) : W g = c * ∏ᶠ v, w v (MGL.eval v g)

variable {W w c}

theorem Factored.eventually (h : Factored W w c) (g : MGL n (Adele F)) :
    ∀ᶠ v : Place F in cofinite, w v (MGL.eval v g) = 1 := by
  filter_upwards [h.normalized, MGL.eventually_maxK g] with v h1 h2
  exact h1 _ h2

end OAI.NumberTheory.Langlands.RS
