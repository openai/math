module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Carry
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Blank
public import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Mask

/-!
# Required deck laws
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Ctx Emb

variable {R : Arith} {x y : Ctx R.Bundle}

open VTape
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R] {t : VTape R G}
variable {D : Deck t} {ι : Type}

/-- Fresh-cell cut with job kernels. -/
def Deck.den (D : Deck t) (w : ℝ) (B : R.Bundle) (X : B.Cut) (J : List (MaskJob B)) :
    ((.leaf B : Ctx R.Bundle).pair (D.cell w)).space.Cut :=
  J.foldr (fun p Y ↦ Y ⊓ p.target.boxPlus (D.ker w (some (p.lo,p.hi)))) (D.screen w (.leaf B) X)

structure Deck.DealAt (D : Deck t) (δ w a b : ℝ) : Prop where
  le : D.pay w (some (a,b)) ≤ b-a
  ge : min w (b-a) - δ ≤ D.pay w (some (a,b))
  shave : ∃ v ≤ w - (b-a) + δ, D.Cuts w (some (a,b)) v

structure Deck.Deal (D : Deck t) (δ : ℝ) : Prop extends D.Clear where
  pos : 0 < δ
  nest {w a b s t : ℝ} : 0 < w → a ≤ s → s ≤ t → t ≤ b →
    D.ker w (some (a,b)) ≤ D.ker w (some (s,t))
  at_ {w a b : ℝ} : 0 < w → 0 ≤ a → a ≤ b → (a = 0 ∨ b ≤ w) →
    D.DealAt δ w a b
  pressure {w : ℝ} (hw : 0 < w) {B : R.Bundle} (h : B.Neutral)
    {X : B.Cut} (hX : t.s.Core B X)
    {J : List (MaskJob B)} (ok : MaskJob.ValidList J w) :
    |rk (D.den w B X J) - MaskJob.pressure J X w| ≤ δ * (1 + J.length) * B.rank

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
