module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Abacus
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Amber
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Keystone
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lease

/-! # When stations admit switches: seam -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT
open Supply

variable {I D ι : Type} {M : Machine I}

/-- Exterior bank free from both seed and tester footprints. -/
def Playbill.Exterior (B : Playbill M D ι) :=
  BankZone B.edict.st.U (fun i => (B.grove.hedge.region i ⊔ B.edict.region i)ᶜ)

variable [AddCommGroup D]

open Filter

/-- Actual bounded-length values on live swarms. Here no cut, just glow. -/
def Viewer.Capped (v : Viewer M) (e : Edict M D ι) :=
  ∀ p, Valuable e.st e.head p →
    ∃ c : ℝ, ∀ᶠ i in e.st.U.f, len _ (v.obj p.box i) ≤ c

variable [Serre.Available.{0}]

structure Playbill.ClearView (B : Playbill M D ι) (v : Viewer M) : Prop where
  aboard : Aboard B.edict.st v.lamp
  dark (i X) : (v.lamp i).τ.app X = 0
  factor (i) : (v.lamp i).factor = 1
  capped : v.Capped B.edict
  reader : B.reader = v.reader B.edict.st.U

structure Playbill.Sent (B : Playbill M D ι) (o : Office M D) : Prop where
  fluent : o.Fluent B.edict.st B.edict.head
  laws : o.Laws B.edict
  reader : B.reader = o.reader B.edict.st.U

end OAI.NumberTheory.Langlands.LatticeModifications.PIT

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Abacus

open _root_.CategoryTheory DG

variable {I D ι T : Type} [AddCommGroup D] [SmallCategory T] {M : Machine I}
  (a : Abacus M D T) (B : Playbill M D ι) {G : Graph}

/-- The live arrows of this abacus are leased. -/
structure Leased (g : G.Map B.seeds) (o : Office M D) : Prop where
  nav (x) {t u} (f : t ⟶ u) :
    (a.roll B).live (g.obj x) t →
    (a.roll B).live (g.obj x) u →
    (o.lease B.edict.st).pass false (a.plate B (g.obj x) t) (a.plate B (g.obj x) u)
      (a.nav B (g.obj x) f)
  stroke {x y} (e : G.edge x y) (t) :
    (a.roll B).live (g.obj x) t →
    (a.roll B).live (g.obj y) t →
    (o.lease B.edict.st).pass false (a.plate B (g.obj x) t) (a.plate B (g.obj y) t)
      (a.stroke B (g.map e) t)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Abacus

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory DG PIT

class SwitchgearAPI : Prop where
  clearView [Serre.Available.{0}] {I D ι : Type} [AddCommGroup D] {M : Machine I}
      {B : Playbill M D ι} {L b v} :
    B.ClearView v → B.Exterior → B.Production L b →
    B.Polished L b
  sent [Serre.Available.{0}] {I D ι : Type} [AddCommGroup D] {M : Machine I}
      {B : Playbill M D ι} {L b o} :
    B.Sent o → B.Exterior → B.Production L b →
    B.Polished L b
  leased [Serre.Available.{0}] {I D ι T : Type} [AddCommGroup D] [SmallCategory T]
      {M : Machine I} {B : Playbill M D ι} {G : Graph}
      {g : G.Map B.seeds} {a : Abacus M D T} {L b o r} :
    B.Sent o → B.Exterior → B.Production L b →
    a.ruler.Runs B.edict → a.Placed B r g → a.Leased B g o

end OAI.NumberTheory.Langlands.LatticeModifications
