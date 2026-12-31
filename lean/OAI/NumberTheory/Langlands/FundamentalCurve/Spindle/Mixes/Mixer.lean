module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage.Horizontal
public import OAI.NumberTheory.Langlands.ScoreLaw
public import Mathlib.MeasureTheory.Group.Convolution

/-!
# Product-face convolution input
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open scoped Ac
open Var
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]

open MeasureTheory

def Mixes (H : S.Horizons) : Prop :=
  ∀ (w v : Ctx Noise) (E F : N) (x : M.Probe w.pos) (y : M.Probe v.pos),
    ∃ (p : S.Deg w E) (q : S.Deg v F) (r : S.Deg (w.pair v) (E ⊗ₒ F)),
      H.Here x p ∧ H.Here y q ∧ H.Here (Sum.elim x y) r ∧
      ∀ {A B C D}, S.Regular w E A → S.Regular w E B → S.Regular v F C → S.Regular v F D →
        ∀ (a : A ≤ B) (b : C ≤ D) (c : S.rect A D ⊔ S.rect B C ≤ S.rect B D)
          a₁ a₂ b₁ b₂ c₁ c₂,
          ((r.slice c c₁ c₂).total =
            (p.slice a a₁ a₂).total * (rk D - rk C) +
            (q.slice b b₁ b₂).total * (rk B - rk A)) →
          (r.slice c c₁ c₂).hn.law =
            (p.slice a a₁ a₂).hn.law ∗ (q.slice b b₁ b₂).hn.law

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
