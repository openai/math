module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tale.Wheel
public import OAI.NumberTheory.Langlands.LatticeModifications.Screening
public import OAI.NumberTheory.Langlands.LatticeModifications.Clone
public import OAI.NumberTheory.Langlands.LatticeModifications.Correct

/-!
# Actor compatibility across a hedge inclusion

Interface. See also Section 76 of Paper 4.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tale
open PIT DG _root_.CategoryTheory
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I D D' ι : Type} [AddCommGroup D] [AddCommGroup D']
  {M : Machine I} {R : M.Revision}

/-- For sharing the Year index between two folios. -/
abbrev pin (f : Folio M D ι) (U : UFrame I) : Folio M D ι :=
  { f with hedge.st.U := U }

variable [Serre.Available.{0}] {A : Ac.{0}} [Tensor A] {U : UFrame I}
  {s : Bench.Setting U M.bench}

/-- Cue and performance at given tinsel, the credentials to be used
in actor-action comparison. -/
structure Pan (f : Folio M D ι) (L : Lab ι) (m : Seal.Mode) (c : s.Tinsel A) where
  l : (pin f U).Liner s
  Y : Mint (Heart.step U s.H)
  ready : (Studio.Gauge.mk l.view Y : (pin f U).studio.Gauge L m _).Ready
  e : Performance ((pin f U).venue L m).C A
  cue : Folio.Prompt.Cue (F := pin f U) (L := L) (m := m)
    ⟨s,l,Y,ready,c⟩ e.action

variable {f : Folio M D ι} {f' : Folio (M.revise R) D' ι}
  {c : s.Tinsel A} {L : Lab ι} {m : Seal.Mode}
  (a : Pan f L m c) (b : Pan f' L m c)

abbrev Pan.prompt : (pin f U).Prompt L m A :=
  ⟨s,a.l,a.Y,a.ready,c⟩

structure Pan.Ready : Prop where
  valid : ∃ n, (pin f U).studio.Valid L n
  plays : a.cue.Plays
  jitter : a.cue.Jitter
  revel : ((pin f U).venue L m).Revel c.rank a.e

variable (j : (pin f U).hedge.Includes (pin f' U).hedge)
  (k : (PIT.relief (pin f U).eff).Map (PIT.relief (pin f' U).eff))
  (d : ((pin f U).venue L m).C ⟶ ((pin f' U).venue L m).C)
  (g : ((pin f U).gen L m).post d.h ≅ ((pin f' U).gen L m).pre (j.graph.box k))
  (v : a.e.action.Move b.e.action (acFunctor d.h))

abbrev xport (x : (pin f U).seeds.Obj) :
    IsoA ((acFunctor d.h) ((pin f U).X L m x)) ((pin f' U).X L m ((j.graph.box k).obj x)) :=
  acIso (Graph.Rep.isoAt g x)

def wheel : Wheel ((pin f U).gen L m) (((pin f' U).gen L m).pre (j.graph.box k))
    a.e.action b.e.action where
  link x _ _ l r :=
    ∃ u, c.vault.holds (pin f U).base u ∧
      a.cue.Sees x u l ∧ b.cue.Sees ((j.graph.box k).obj x) u r

/-- The comparison on seed actors is compatible with active links in
the first bank. Moreover on thread actors, it is the one given by
seating on seed vertices on both sides. -/
def Copy : Prop :=
  ∃ S : (wheel a b j k).Spool (acFunctor d.h) id,
    (∀ x z,
      (v.app ((pin f U).X L m x) z).hom =
        b.e.action.map (xport j k d g x).hom (aid z) ≫ₐ (S.app x z).hom) ∧
    ∀ x t, (b.cue.sit ((j.graph.box k).obj x) t).hom =
      (S.app x (c.via t)).hom ≫ₐ (acFunctor d.h).map (a.cue.sit x t).hom ≫ₐ
        (xport j k d g ((pin f U).plus x t)).hom

class API : Prop where
  transfer {I D D' ι : Type} [AddCommGroup D] [AddCommGroup D']
    {M : Machine I} {R : M.Revision}
    [Serre.Available.{0}] {A : Ac.{0}} [Tensor A] {U : UFrame I}
    {s : Bench.Setting U M.bench}
    {f : Folio M D ι} {f' : Folio (M.revise R) D' ι}
    {c : s.Tinsel A} {L : Lab ι} {m : Seal.Mode}
    {a : Pan f L m c} {b : Pan f' L m c}
    {j : (pin f U).hedge.Includes (pin f' U).hedge}
    {k : (relief (pin f U).eff).Map (relief (pin f' U).eff)}
    {d : ((pin f U).venue L m).C ⟶ ((pin f' U).venue L m).C}
    (g : ((pin f U).gen L m).post d.h ≅ ((pin f' U).gen L m).pre (j.graph.box k)) {r} :
    a.Ready → b.Ready →
    ((pin f U).scene L).Runs m ((pin f' U).venue L m).P.price r d →
    ∃ v, Copy a b j k d g v

end OAI.NumberTheory.Langlands.LatticeModifications.Tale
