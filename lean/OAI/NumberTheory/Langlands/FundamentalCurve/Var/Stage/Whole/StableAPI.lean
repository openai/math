module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage.Stability

/-!
# Criterion: stability of the whole spectator
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage

open scoped Ac
open Matrix

variable {M : ModeAlg} {N C : Ac.{0}}
variable [Tensor N] [Abel C] [Tensor C] [Measured C] [TensorMeasured C]

variable (S : Stage M N C)

/-- To check Stable (under Laws), enough to check this upper bound on whole rooms. -/
structure Whole : Prop where
  left (w w' : Ctx Noise) (E F : N)
      {X : M.Sq w.pos} (hw : Nonempty w.pos) (hX : M.PSD X)
      (J : CutTilt (Sb (S.room w E))) (hJ : J.Uses (S.Regular w E)) (t u : ℝ)
      (hu : ∀ v, S.Regular w E v → S.d X v + J.bonus v - t * rk v ≤ u) :
    ∀ v, S.Regular (w.pair w') (E ⊗ₒ F) v →
      S.d (fromBlocks X 0 0 0) v + (J.refMap (S.cells w w' E F).left).bonus v - t * rk v ≤
        rk (⊤ : Sb (S.room w' F)) * u
  right (w w' : Ctx Noise) (E F : N)
      {X : M.Sq w'.pos} (hw : Nonempty w'.pos) (hX : M.PSD X)
      (J : CutTilt (Sb (S.room w' F))) (hJ : J.Uses (S.Regular w' F)) (t u : ℝ)
      (hu : ∀ v, S.Regular w' F v → S.d X v + J.bonus v - t * rk v ≤ u) :
    ∀ v, S.Regular (w.pair w') (E ⊗ₒ F) v →
      S.d (fromBlocks 0 0 0 X) v + (J.refMap (S.cells w w' E F).right).bonus v - t * rk v ≤
        rk (⊤ : Sb (S.room w E)) * u

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage
