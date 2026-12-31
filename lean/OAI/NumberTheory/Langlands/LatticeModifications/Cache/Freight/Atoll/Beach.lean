module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Atoll
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Lanyard
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tape.Neutral

/-! Channel at canonical markers. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open Cuisine Emission

variable {I : Type} {K : Ac.{0}} [Tensor K] {S : Theme I} [Serre.Available.{0}]
variable {x : Years K S} {U : UFrame I} {m : S.Records} {F G : Face}
variable {A B : x.Layouts} {T : Type} {l : Filter T} {H : Heart} {Z : Type}



namespace Atoll
variable {r : Recipe U (x.lamp m) Z} {lx ly}
variable {a : Flute (x.resize B) U G m l H} (d : Bool)
variable (b : Atoll x U m F G A B r lx ly) (e : a.via.Exact)
variable (xw : Qty) (yw : T → Qty)
variable {p q : Batch (x.machine m).N} {f : Tape (x.machine m) p q}

abbrev beach :=
  (b.cove e).channel xw yw _ _ _ d b.sync.choose_spec

theorem edge (w : Even (m.station U F) (x.lamp m) xw (permanent x U F m).mark f) :
    (b.beach d e xw yw).anchor.Edge (x.lamp m) f :=
  let h := (b.beach d e xw yw).anchor
  ⟨w.level.left,w.level.right,
   (Tape.neutral_iff_meal b.basin.bright
     (Trim.ok b.basin.bright (h.port w.level.left).trim)
     (Trim.ok b.basin.bright (h.port w.level.right).trim) f).mp w.neutral,
   w.level⟩

theorem edge_t (t) (w : Even (m.station U G) (x.lamp m) (yw t) (permanent x U G m).mark f) :
    ((b.beach d e xw yw).moving t).Edge (x.lamp m) f :=
  let h := (b.beach d e xw yw).moving t
  ⟨w.level.left,w.level.right,
   (Tape.neutral_iff_meal b.basin.bright
     (Trim.ok b.basin.bright (h.port w.level.left).trim)
     (Trim.ok b.basin.bright (h.port w.level.right).trim) f).mp w.neutral,
   w.level⟩

variable [GeneralizedBooleanAlgebra Z]

def Counts : Prop :=
  ∃ fee, r.Good (m.station U b.face) b.wide fee

theorem Counts.symm {b : Atoll x U m F G A B r lx ly} (g : b.Counts) :
    b.symm.Counts := g

open Tube
theorem earned (g : b.Counts)
    (hot : lx xw) {cost : T → Qty} (w : ∀ᶠ t in l, ly (yw t) ∧ cost t = xw + yw t)
    {p q : Parcel T (x.machine m)} {i : a.tube.obj p ≅ a.tube.obj q}
    (path : (b.beach d e xw yw).manifest.Path i) :
    Earn (a.tube.collateral r cost p) (a.tube.collateral r cost q) i :=
  (b.cove e).earn_channel g.choose_spec path (w.mono fun _ h => ⟨h.2,b.add hot h.1⟩)
