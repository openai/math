module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Scroll.Intaglio
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar.Die.Press.Imprint
import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Jubilee.Wages.Sailer

/-! # Unroll the scroll -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
namespace Scroll.Roll

open PIT Supply Wall Cache Emission Peak Rees Teller Mandate

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
    {q : Nat.Primes} {l : S.Scope q} {y : ℕ → S.QuakeShape}
    {P : Site l y}
    {I : Type} {C : Ac.{0}} [Tensor C] {T : Theme I}
    {x : Years C T} {U : UFrame I} {m : T.Records} {p : x.Wide}

variable {v : Van U m (x.wide p m).lamp P}
variable {j : Jubilee P}
variable {h : Perch x U P.X P.Y m}

variable [Serre.Available.{0}] {w : Scroll v j h}

theorem press (k : w.Roll) :
    w.die.Press (duo v j h) w.shore := by
  obtain ⟨_,W⟩ := k.wages
  exact
    { margin := rfl
      window := k.window
      roll := k.pay
      face := rfl
      wealth := W.start.wealth
      glass := k.quest.fair.toGlass
      paid _ o := k.paid o
      shines _ := k.shines
      stockX := W.powder.receives.sealed.stock _
      stockY := W.powder.receives.sealed.stock _
      unaryX _ := W.unaryX k.window
      unaryY _ := W.unaryY k.window }

variable [DG.RoofLaw] [ArsenalLaw] [MintLaw]

theorem unroll (v₀ : Fissure.Licenses) (k : w.Roll) : w.Taker :=
  have p := k.press
  have t := p.tempered _ _ k.reachesX k.reachesY rfl rfl
  fun e f g => p.issue v₀ e k.layout t k.collateral f g

end Scroll.Roll

theorem earn [ArsenalLaw] [MintLaw] (v₀ : Fissure.Licenses) :
    TakerLaw where
  file e := (ArsenalLaw.armed e).file
  issue k := k.unroll v₀

end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
