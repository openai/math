module

public import OAI.NumberTheory.Langlands.LatticeModifications.Year
public import OAI.NumberTheory.Langlands.LatticeModifications.SlotSplit
public import OAI.NumberTheory.Langlands.LatticeModifications.EntryMorning

/-!
# A costume year at the bare station
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

open Emission PIT

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}

namespace Costume

structure Staged (x : Costume E S) (v : x.View) : Prop where
  stocks : (x.year v).Stocks (x.buttons v)
  /-- `Year.Wide`. -/
  wide : ∀ a : x.B.N, ∃ w, (x.year v).rank w = x.B.rank a
  balanced : (x.lamp v).Balanced
  on {a : S.Record} : a.Sound → (x.gear a).On a.tray.kit.tokens
  focused {a : S.Record} : a.Sound → (x.gear a).Focused a.tray.kit.tokens
  yawns {a : S.Record} : a.Sound → (x.year v).Open a (x.buttons v)
  slotSplit {a : S.Record} : a.Sound → (x.gear a).book.SlotSplit a.tray.kit.tokens

end Costume

class StageKit : Prop where
  staged {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script} {x : Costume E S} :
    E.On → x.Ready → ∀ v, x.Staged v
  equipped {K : Ac.{0}} [Tensor K] {E : Costumer K}
      {I : Type} {T : Theme I} {x : Costume.Yearly E T} :
    E.On → (∀ i, (x i).Ready) → ∀ v U, (x.years v).Equipped U (x.buttons v)

end OAI.NumberTheory.Langlands.LatticeModifications
