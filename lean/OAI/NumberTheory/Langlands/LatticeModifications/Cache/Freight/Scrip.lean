module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.KiteKick
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Rest
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Breeze

/-! Road eligibility for a stamp change supported in a region. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}

open Tube

inductive Scrip (s : PIT.Station I) (L : Lamps M) (R : Region M)
    (a : Stamp M) : (b : Stamp M) → Road a.batch b.batch → Prop
  | rest : Scrip s L R a a (rest a.batch)
  | kite {b} (z : Kite M a b) : z.OpenSky s L R → Scrip s L R a b (kiteRoad z)

