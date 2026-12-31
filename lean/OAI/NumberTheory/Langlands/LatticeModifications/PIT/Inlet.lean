module

public import OAI.NumberTheory.Langlands.Serre.AbelDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.FairWind
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Soundings
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Endorse

/-!
# Remaining low sea obligations

Local pieces sufficient to finish Harbor and OpenSea.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply

structure Inlet {I D ι : Type} [AddCommGroup D] {M : Machine I}
    (s : Station I) (o : Office M D) (h : Heading D ι) : Prop where
  runs {n : ℕ} {Y : Fin n → I → Tokens} {E : Battery M} {fee : Entry I D}
      (f : ∀ j, StepOp (Y j) E) :
    Schedule.SetUp s fee Y E →
    WalksFee s o.duo h fee.width fee.yaw f →
      RunsFee s s.Open o.duo h fee.width fee.yaw (fun j => Op.ofStep (f j))
  pulse {Y} (g : Pulse M Y) (fee : Entry I D) :
    Rooted s o h fee g →
    (o.orders s s.Open h).Pulses s.U fee g
  emits (sun : Sun M) (d : D) (kill : Bool) :
    sun.Pays s h o d kill →
    sun.Emits s.U (o.orders s s.Open h) d kill

def InletLaw :=
  ∀ {I D ι : Type} [AddCommGroup D] {M : Machine I}
    {s : Station I} {o : Office M D} {h : Heading D ι} {B},
    Ward s o.duo h B → h.Valid s.F → Inlet s o h

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}

theorem Anchor.readHarbor [Serre.Available.{0}] {s : Station I} {p : Lamps M} {B}
    (a : Anchor s p B) : Reckons s p :=
  a.soundings.reckon

theorem InletLaw.harbor [Serre.Available.{0}] (l : InletLaw) {s : Station I}
    {o : Office M D} {h : Heading D ι} {B}
    (w : Ward s o.duo h B) (v : h.Valid s.F) :
    Harbor s o h where
  rules := w.rules w.toAnchor.readHarbor
  runs := (l w v).runs
  invoice := w.invoice w.toAnchor.readHarbor
  leak x y := w.invoice_leak w.toAnchor.readHarbor x y
  patrol g _ u := w.outpost.patrol u g
  schedule _ := Schedule.Licensed.approves
  pulse := (l w v).pulse
  emits := (l w v).emits

theorem PeerPrinciple.standard [Serre.Available.{0}] (k : PeerPrinciple) {f}
    (h : NorthWind.Works f) : f.Standard := by
  intro I M s p a
  have w : FairWind s p (f.provider s M) := ⟨a,h a⟩
  exact w.sea w.anchor.readHarbor k

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
