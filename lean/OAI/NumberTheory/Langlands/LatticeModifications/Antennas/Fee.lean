module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Rod
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.HornLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.PipeLaw

/-! # Lace fees on the lunar edge -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas

open scoped Ac
open _root_.CategoryTheory Emission PIT Supply ArithmeticShtukas Jewel

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {I J : Type} {S : Theme I} {T : Theme J}
  {x : Years K S} {y : Years K T} {U : UFrame I} {V : UFrame J}
  {F : Face} {m : S.Records} {n : T.Records}

lemma InclLeg.allowsRow {n : S.Records}
    {α : house x U F m ⟶ house x U F n} (g : InclLeg α) :
    g.Allows (Rod.Row α) :=
  ⟨g.linked.carries.some, Rod.Row.clone g.inc _⟩

lemma LensLeg.allowsFly {α : house x U F m ⟶ house y V F n}
    {π : U.Branch V} {k : Shift x π y}
    (g : LensLeg (k.projector F m n) α) :
    g.Allows (Rod.Fly k α) :=
  ⟨Blade.carried (eff := F.plainHead.eff)
    (X := (seedsGen (bill x U F m) F.cone).post α.h)
    (Y := seedsGen (bill y V F n) F.cone) g.emits.admits g.emits.carries.some (0 : Idle),
    Rod.Fly.via g.emits.gusset⟩
