module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Cashier.Teller
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Metered

/-!
# Ready cashiers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


open Tide

class DayActor : Prop where
  ready {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight}
    {U : UFrame I} {p : (f.years I).Buttons} {F : Face} {c : Seal.Mode} {s m}
    (b : StarFinder f U F m c) :
    c.up → f.W.Inert → Primed U p s F m → b.cashier.Ready

class NightActor : Prop where
  ready {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight}
    {U : UFrame I} {p : (f.years I).Buttons} {F : Face} {c : Seal.Mode} {s m}
    {τ : XP.Narrow (f.years I)} {k}
    (b : MoonFinder f U F m c τ k) :
    c.up → f.W.Inert → Primed U p s F m → τ.Backed U F k m p s →
    b.cashier.Ready

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
