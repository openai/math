module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube.PadOps
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube.PulseOps

/-! Pier edges at pads. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open _root_.CategoryTheory Cuisine Germs

variable {I : Type} {M : Machine I} {I' : Type} {N : Machine I'}
variable {T : Type} {l : Filter T} {H : Heart} {Z : Type}
variable [Serre.Available.{0}]


namespace Tube
variable {a : Tube l H M} {d : Bool} {p q : Batch M.N} {v w : Grain M.N}
variable {r : Recipe a.U a.lamps Z} {x y : T → Qty}

namespace Pad

theorem firm (h : a.Pad d p v) : (a.pier r d p v x).Firm := h.feed

theorem toll (h : a.Pad d p v) (k : a.Pad d q v) (f : Tape M p q) :
    (a.pier r d p v x).Edge (a.pier r d q v y) (toll f v) (a.across d f v) :=
  h.across k f

theorem haul (h : a.Pad d p v) (k : a.Pad d p w) (g : Shoot M v w) :
    (a.pier r d p v x).Edge (a.pier r d p w y) (haul p g) (a.along d p g) :=
  h.along k g

