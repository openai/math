module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.PickAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.HB.Law.HBLaw

/-!
# Two-variable shear criterion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections.Toric (DyadRoot)
open scoped Ac

variable {B : Base} {G : Type} [Finite G]

structure Rake (H : Axes B.R) (S : SectorRay B G) : Prop where
  law {w : ℝ} : 0 < w → (H w).Law
  neutral {w : ℝ} (hw : 0 < w) (b : ℝ) : ((H w).twist S b).Neutral
  start {w : ℝ} (hw : 0 < w) : (H w).E.Integral ((H w).twist S 0) (aid _)
  step {w A : ℝ} {m : ℕ} (hw : 0 < w) (hm : 0 < m) (hA : m*w < A)
    {e : ℤ} (he : |e| ≤ 1) (b c : ℝ) :
    let x := H A
    let y := H w
    ∃ N : Reg B.R, N.b.rank = A - m*w ∧
      ∃ f, ((x.twist S b).tensor (y.twist S c)).Integral
        ((y.twist S (m*(e*b) + c)).tensor N.b) f ∧ f.Epic ∧
      ∀ (a t : DyadRoot) (h r : ℝ), 0 ≤ h → 0 ≤ r →
        f.push ((x.pkt (.ofDyad a) h).tensor (y.pkt (.ofDyad t) r)) ≤
          (y.pkt (.ofDyad ((a^e)^m * t)) (h+r)).tensor ⊤

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
