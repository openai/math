module

public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Score
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.TemplateLaws

/-!
# Uniform common-input compiler interface

`Maker n ε` supports through-cloud seed prescriptions (API
for any small type of gate primitives). At budget n it handles
a pair at once, supplies an auxiliary register and cable in
common, and writes individual plans playing on that baseline.
Its w and M are uniform. Error at most ε signal units is guaranteed
uniformly on `EvaluationScale.Trial` clouds and bounded interpretations
of the used gates; the prescriptions produced don't depend
on the choice of trial nor of interpretation.

Credits as in `Syntax`, `Plan`.

See also `Operand.mock`, inserting the plan and applying the
final gate (extended).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit PeriodBounds Filter

variable {ι : Type} {X Z : Reg ι}

namespace EvaluationScale

structure Trial [OperatorBounds] (d : EvaluationScale ι) (C : PriceSystem ι) : Prop where
  flagTemplateLaws : FlagTests.FlagTemplateLaws C
  allows : C.fire.Allows d.L
  step : C.step = d.step
  ultra : (C.U : Filter ι) ≤ d.ℓ

variable {G : Reg ι → Type*}

structure Receipt (d : EvaluationScale ι) (n M w : ℕ) (ε : ℝ) (x : Seed G X)
    (b : Cable (X.prod Z)) (p : Plan G (X.prod Z)) : Prop where
  aux : DivPow Z X
  stage : d.Stage M b
  form : p.Form d.R M
  reads : p.Reads x
  guard : p.Guard (w * d.R)
  size : p.size = M
  cost : ∀ [OperatorBounds] (C : PriceSystem ι), d.Trial C → ∀ σ,
    x.All (Earnings C σ (n * d.R)) →
    dist (planEval C σ b p)
      (x.eval C σ ⊠ hallO C (Z.safe C.mood)) ≤ ε * d.R

end EvaluationScale

structure Maker (n : ℕ) (ε : ℝ) where
  M : ℕ
  w : ℕ
  w_pos : 0 < w
  w_le : w ≤ M
  make {ι : Type} {X : Reg ι} {G : Reg ι → Type}
    (d : EvaluationScale ι) (x : Bool → Seed G X) (h : ∀ i, d.InputBounds n (x i)) :
    ∃ (Z : Reg ι) (b : Cable (X.prod Z)), ∀ i, ∃ p, d.Receipt n M w ε (x i) b p

class CommonInput : Prop where
  ready (n : ℕ) (ε : ℝ) (he : 0 < ε) : Nonempty (Maker n ε)

theorem Maker.available [CommonInput] (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    Nonempty (Maker n ε) := CommonInput.ready n _ he

end OAI.NumberTheory.Transcendence.VolumeComparison
