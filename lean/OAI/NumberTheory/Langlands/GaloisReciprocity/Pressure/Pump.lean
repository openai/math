module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.PressureTheorem.LocalAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.FareLaw.LawAPI
public import OAI.NumberTheory.Langlands.Dispatch
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.HighResult

/-!
# Pressure by fare law
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure

open ArithmeticGeometry.Langlands


open ArithmeticIntersections Arith Mixed

/-- Pressure from the LF law. Cut before major closures, taking API hypotheses. -/
theorem pump [Annuli.Pricer] [EvalRank] [EvalConvolution]
    [∀ R : Arith, R.GroupingKit] [Price.SlotLossAPI] [∀ R : Arith, R.Excess] [Digit.API]
    [BoxBranchAPI] [BT.AptAPI.{0}] [WordRankLaw] [FruitLaw] [LineReady]
    (f : FareLaw) :
    PressureTheorem where
  bound := by
    intro _ B _ _ T s d N G M hs hd hg hm hj
      S ℓ _ m ι _ dims L _ _ _ mark k sharp valid h ε he
    let c : Campus B := ⟨T,s,d,N,G,M⟩
    have g : c.Good := ⟨hs,hd,hg,hm,hj⟩
    have : Request.PoleAPI := poleAPI
    have bp := (f.fair valid h he).bound (c:=c) g g.bright
    exact bp

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure

