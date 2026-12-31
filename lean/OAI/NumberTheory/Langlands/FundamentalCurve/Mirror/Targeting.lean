module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Marina
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Par
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Near

/-! Targeting: stage criterion on one-letter probes only. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion Spindle
open scoped Ac Space

set_option autoImplicit false

open Var
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel N] [Tensor C] [Abel C]
variable [Space N] [Space C] {S : Stage M N C} {X : C} {s : Sheet S X}

variable [Measured N] [Measured C] [TensorMeasured C]
variable [LengthComplete N] [LengthComplete C]
variable [SpaceTensor C] [Wired S]
variable [Phases] [Division] [TorsionData] [UnaryLaws]

open Filter
open scoped Classical
variable {I Λ : Type} {x : I → C}


abbrev HullLane := Lane .leaf

abbrev Skiff (τ : BaseToll Λ) (w : Tree) (s : Sheet S X) (n : ℤ) :=
  Kit s n (wordToll τ w)

namespace Skiff

variable {τ : BaseToll Λ} {w : Tree} {n : ℤ} (k : Skiff τ w s n)

abbrev back (W : Bank N) := k.a.Backed W

def Shields (A : Sb X) :=
  (∀ x y, (k.wind x y).push A ≤ A) ∧ ∀ l x y, (k.slide l x y).push A ≤ A

def Paid {J : Type} [Fintype J] (A B : J → Sb X) (t : J → w.pos → Λ) (p) :=
  Near (k.a.room.par n p) A B (fun j => deg (wordToll τ w (t j)) p)

end Skiff

def Targeted (W : Bank N) (U : UFrame I) (r : Negative S x Λ) (τ : BaseToll Λ) :=
  ∃ (n : I → ℤ) (k : ∀ i, Skiff τ .leaf (r.tray i).s (n i)),
    (∀ i, n i ≠ 0 ∧ (k i).back W ∧ ∀ j, (k i).Shields ((r.tray i).F.cut j)) ∧
    ∀ p c, 0 < c → ∀ᶠ i in U.f,
      (k i).Paid (r.tray i).F.lo (r.tray i).F.hi (r.key i .leaf) p c


class TargetLaw : Prop where
  lit {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel N] [Tensor C] [Abel C]
    [Measured N] [Measured C] [TensorMeasured C] [LengthComplete N] [LengthComplete C]
    [Space N] [SpaceTensor N] [Space C] [SpaceTensor C]
    {S : Stage M N C} [Wired S]
    {I Λ : Type} {x : I → C}
    {W : Bank N} {U : UFrame I} {r : Negative S x Λ} {τ : BaseToll Λ} :
    W.Deep → S.Laws → (∀ i, len C (x i) = 1) → Targeted W U r τ → Lit U r τ

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
