module

public import OAI.NumberTheory.Langlands.LatticeModifications.Salaire.Contract.Tender
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.TesterTheorem
import OAI.NumberTheory.Langlands.LatticeModifications.Salaire.Gear.GearFacts
import OAI.NumberTheory.Langlands.LatticeModifications.Salaire.Payee.SalaryPrint

/-!
Pod inspection.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

set_option backward.isDefEq.lazyProjDelta false
open _root_.CategoryTheory
open Emission Supply PIT Cuisine Hold
open scoped Ac Topology

namespace Salaire

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {m : S.Records} {Y : Face}
variable [Serre.Available.{0}]

namespace Contract

open ArithmeticShtukas.Bear
variable {g : Payee x U m Y} {Z : Type} [GeneralizedBooleanAlgebra Z]
variable (c : Contract g Z) (k : Gear x U m Y) (a : g.Seed) {X} (f : X ⟶ g.gen.obj (k.load g a)) (r : Wage.Rates Z)

abbrev transfer {q q' : g.Packet} (e : q ⟶ q') :
    Mor (c.row k a q).tgt (c.row k a q').tgt :=
  c.wage.map c.mask _ _ _ _ (k.tape g a e)

abbrev forward {q q' : g.Packet} (e : q ⟶ q') :
    Mor (c.row k a q).src (c.row k a q').src :=
  c.wage.forward _ _ _ _ (k.tape g a e)

namespace Tender
variable {c k a f r} (t : c.Tender k a f r)
include t

lemma pin_monic {q} (h : c.ok a q) : Mor.Monic ((c.pod k a r).pin q) := by
  refine .of_seq (g := k.link g a q) ?_
  rw [t.pin_seq h]
  exact Wage.cropped_mono ..

lemma forward_link {q q'} (h : c.ok a q) (h' : c.ok a q') (e : q ⟶ q') :
    c.forward k a e ≫ₐ (c.pod k a r).pin q' =
    (c.pod k a r).pin q ≫ₐ g.roll.map (k.load g a) e := by
  obtain ⟨_, _, w⟩ := t.inst.canopy
  refine (t.mono h').cancel.mp ?_
  erw [Mor.seq_assoc, t.pin_seq h', Mor.seq_assoc,
    ← k.link_tape a w (t.valid.live h) (t.valid.live h') e,
    ← Mor.seq_assoc, t.pin_seq h]
  exact (t.valid.paid h h' e).forward_seq

variable [Upper.Theorem] [LengthComplete g.G]

lemma printed : (c.pod k a r).Printed := by
  obtain ⟨_, cs⟩ := t.inst.crew
  refine ⟨fun e => c.transfer k a e, g.print t.staff cs t.valid.sailing a, ?_⟩
  intro q q' e h h'
  exact ⟨c.forward k a e, t.forward_link h h' e,
    (t.amount h).square t.av (t.amount h') (t.valid.paid h h' e) c.mask⟩

theorem ready : (c.pod k a r).Ready c.mask where
  tail := t.valid.tail _
  live _ := t.live
  mono _ := t.pin_monic
  assembly _ h := ⟨_, (t.amount h).assembly t.av _⟩
  printed := t.printed

end Tender
end Contract
end Salaire

end OAI.NumberTheory.Langlands.LatticeModifications
