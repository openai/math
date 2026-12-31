module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Threads
public import OAI.NumberTheory.Langlands.Mor.Regular
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Setting
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Value

/-!
# The ambient hypothesis on a playbill

Used to produce actor performance. Requires the canonical grove with
open hedge, hence we offer a short spelling of target playbills.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open _root_.CategoryTheory Filter
open scoped Ac

variable {I D ι : Type} [AddCommGroup D]
variable {M : Machine I}

/-- Data for a playbill on a canonical grove. -/
structure Folio (M : Machine I) (D ι : Type) where
  edict : Edict M D ι
  reader : Reader M D
  hedge : Hedge M
  stamp : Stamp M

namespace Folio
variable (F : Folio M D ι)

abbrev bill : Playbill M D ι := ⟨F.edict,F.reader,F.hedge.grove,F.stamp⟩

abbrev seeds := F.bill.seeds
abbrev eff := F.edict.head.eff

abbrev roll := F.bill.roll
abbrev Token := F.edict.Packet
abbrev box (x : F.seeds.Obj) (p : F.Token) := (F.bill.plate x p.val).box

abbrev ray (x : F.seeds.Obj) {p q : F.Token} (u : p ⟶ q) :
    MX M (F.box x p) (F.box x q) :=
  (F.edict.program.rep u).wl (F.bill.context x).sheet.box

abbrev stroke {x y : F.seeds.Obj} (e : F.seeds.edge x y) (p : F.Token) :
    MX M (F.box x p) (F.box y p) :=
  F.bill.stampMX (F.hedge.grove.mx _ e) p.val

abbrev U := F.hedge.st.U

abbrev thread := F.hedge.thread

abbrev Setting := Bench.Setting F.U M.bench

structure Open : Prop where
  clear : F.hedge.Open
  bank : ∀ᶠ i in F.U.f, (M.bench i).S.Bank (F.hedge.region i)

def Bound :=
  ∀ x p, F.roll.live x p → ∃ c, ∀ᶠ i in F.U.f,
    (M.bench i).rank (M.value (F.box x p) i) ≤ c

variable {F}

/-- Ambient wire on live pairs. -/
abbrev wire (b : F.Bound) (x p) (hx : F.roll.live x p) : F.thread :=
  ⟨M.value (F.box x p), b x p hx⟩

variable [Serre.Available.{0}]

/-- The heart of the reader sees the step of observations,
and live pairs are realized in ambient wires. -/
structure Liner (F : Folio M D ι) (s : F.Setting) where
  bound : F.Bound
  view : AF F.reader.heart.C s.E
  mask (i) : M.Mask i
  row (x p) (h : F.roll.live x p) :
    Mor (view (F.roll.obj x p)) (s.see (wire bound x p h))

namespace Liner

variable {s : F.Setting} (L : F.Liner s)

abbrev wire (x p) (h : F.roll.live x p) := Folio.wire L.bound x p h

def read {x y p q} (hx hy) (u : MX M (F.box x p) (F.box y q)) :
    Mor (s.see (L.wire x p hx)) (s.see (L.wire y q hy)) :=
  s.arr (fun i => u.fire i (L.mask i))

structure Tracks : Prop where
  scale : L.view.Scales 1
  split (x p h) : (L.row x p h).SplitMono
  ray (x) {p q : F.Token} (u : p ⟶ q) (hp hq) :
    L.view.map (F.roll.map x u) ≫ₐ L.row x q hq =
      L.row x p hp ≫ₐ L.read hp hq (F.ray x u)
  stroke {x y} (e : F.seeds.edge x y) (p hx hy) :
    L.view.map (F.roll.stroke e p) ≫ₐ L.row y p hy =
      L.row x p hx ≫ₐ L.read hx hy (F.stroke e p)

end Liner
end Folio
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
