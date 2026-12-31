module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.CostAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.NarrowAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.BoxHop
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.SpindleWire
public import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.MarkLaw
import OAI.NumberTheory.Langlands.Base.PalettesBase

/-!
# Winding cost from payments
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticGeometry.Langlands

open ArithmeticIntersections Mixed Arith Meters

lemma markers_ok {R : Arith} [R.Coherent] [HaveSys] {N : Sky finiteKit R}
    (G : GLift N) [G.Sound] (hr : EN.HasRate N.gen 1) :
    (markers G).OK where
  neutral _ := G.neutral ..
  rank _ := G.dim ..
  clear r := mark_clear G r
  law r := mark_law G r hr
  same := mark_same G

theorem windCostAPI
    [RedBounds] [PNT.PDiffLaws] [KernelDiffAPI] [ShelfAPI]
    [WindPayAPI] [NarrowAPI] [SpindleWireAPI] [ColorTheory]
    [HaveTiltTrick] [HaveGroupingKit] [∀ R : Arith, R.Excess]
    (hw : ∀ B : Base, [B.Valid] → WireMatch B) :
    WindCostAPI where
  windCost {ℓ} _ _ _ _ ρ hρ F := by
    obtain ⟨c,hc,hp⟩ := windPay ρ hρ
    obtain ⟨b,hb,h⟩ := exists_cost_of_narrow ρ hρ.continuous hρ.finitelyRamified F
      (4 * c * Real.log ℓ)
    refine ⟨b,hb,?_⟩
    intro _ B _ T s d N G M hs hd hg hv hj
    exact h B (hw B) s hs (fun hw => spindleWire hs hw) (boxHop B.palGood hs _)
      _ (markers_ok G hv.rate_eq) (NarrowAPI.pay hs hg hv hc (hp hs hd hg hv hj))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
