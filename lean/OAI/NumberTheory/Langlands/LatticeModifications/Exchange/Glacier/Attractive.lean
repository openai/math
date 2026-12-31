module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis.Bivouac
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Bill

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier

open Emission Supply PIT Pair Illum Borealis DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} [Serre.Available.{0}] [Db.Law]
  {f : Starlight} {U : UFrame I} {e : Spool f U}
  {F : Face} {m : f.records I} {c : Seal.Mode}
  {wide : Qty → Prop} {x : Bare e F m c wide}


/-- At this bare appointment the listed charge is quotable (all bands, venue prices). -/
def Attractive (bank : Pair.Bank (f.A U)) (x : Bare e F m c wide) (χ : x.hall.cat → ℂ) : Prop :=
  ∀ z ∈ x.O.L.tube,
    ∀ {ι : Type} [Finite ι] {dims : ι → ℕ} {p : Panel dims}
      (a : (x.lens.album x.scope).Band p) {b : Budget},
      a.Fits b (x.O.venue.P.price z) →
      ∃ K, Deal.CQuotes bank (x.setup.booth a b (x.O.venue.P.price z)) χ K

/-- Some band can be played. -/
def Magnetic (x : Bare e F m c wide) : Prop :=
  ∃ z ∈ x.O.L.tube, ∃ (ι : Type) (_ : Finite ι) (dims : ι → ℕ)
    (p : Panel dims) (a : (x.lens.album x.scope).Band p) (b : Budget),
    a.Fits b (x.O.venue.P.price z) ∧ (x.setup.booth a b (x.O.venue.P.price z)).Good

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier
