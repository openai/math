module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Settles
public import OAI.NumberTheory.Langlands.LatticeModifications.TideCross
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Shift

/-!
# Sampling cross-comparisons
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

open PIT Supply Emission Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K]
variable {I : Type} {S : Theme I} {x : Years K S}
variable {U : UFrame I}
variable {J : Type} {W : UFrame J} {N : J → Type} {V : ∀ j, UFrame (N j)}
variable {Z : Type}

def Buoy.resize {B : Type} (t : Buoy I K) (g : B → I) (q : Qty) : Buoy B K :=
  { t.reindex g with fare := q }

variable (π : (W.bind V).Reindex U)

/-- Years on a row. -/
abbrev rowYears (x : Years K S) (j : J) := x.pull (slice π j)
abbrev rowButtons (p : x.Buttons) (j : J) : (rowYears π x j).Buttons :=
  fun k => p (slice π j k)
abbrev rowRecords (m : S.Records) (j : J) : (S.pull (slice π j)).Records :=
  fun k => m (slice π j k)
abbrev rowStation (F : Face) (m : S.Records) (j : J) :=
  (rowRecords π m j).station (V j) F
abbrev rowHarbor (x : Years K S) (F : Face) (m : S.Records) (j : J) :=
  (rowYears π x j).harbor (V j) F (rowRecords π m j)
abbrev rowMachine (x : Years K S) (m : S.Records) (j : J) :=
  (rowYears π x j).machine (rowRecords π m j)
abbrev rowLamp (x : Years K S) (m : S.Records) (j : J) : Lamps (rowMachine π x m j) :=
  (rowYears π x j).lamp (rowRecords π m j)
abbrev rowBatch (x : Years K S) (m : S.Records) (a : Batch (x.machine m).N) (j : J) :
    Batch (rowMachine π x m j).N :=
  fun k => a (slice π j k)

variable [Serre.Available.{0}]

/-- Row-wise sampling claim at the specified width pairs. -/
def SampleCross (x : Years K S) (F : Face) (m : S.Records) (w : Qty → (J → Qty) → Prop)
    (r : Recipe U (x.lamp m) Z)
    (r' : ∀ j, Recipe (V j) (rowLamp π x m j) Z) :=
  ∀ {q qs a y d c}, w q qs →
    Swell (x.machine m) (m.station U F) q a y d c →
    (∀ᶠ j in W.f, Approaches (V j) F (fun k => y (slice π j k)) (qs j)) →
    ∀ z, Settles (fun i => (x i).lamp.H) π (glow (x.lamp m) a) (r.k q a z)
      (fun j => (r' j).k (qs j) (rowBatch π x m a j) z)

def SampleSails {F : Face} {m : S.Records} (w : Qty → (J → Qty) → Prop)
    (ink : Inlay (x.harbor U F m) Z)
    (ink' : ∀ j, Inlay (rowHarbor π x F m j) Z) :=
  ∀ t : Buoy I K, ∀ {qs}, w t.fare qs →
    t.Valid (x.harbor U F m) →
    (∀ᶠ j in W.f, (t.resize (slice π j) (qs j)).Valid
      (rowHarbor π x F m j)) →
    ∀ z, Settles (fun i => (x i).lamp.H) π
      (glow (x.lamp m) (t.batch (x.harbor U F m))) (ink.k t z)
      (fun j => (ink' j).k (t.resize (slice π j) (qs j)) z)

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide
