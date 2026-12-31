module

public import OAI.NumberTheory.Langlands.LatticeModifications.Salaire.Contract
public import OAI.NumberTheory.Langlands.LatticeModifications.Salaire.Pinch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Pod
public import OAI.NumberTheory.Langlands.PayProof
import OAI.NumberTheory.Langlands.LatticeModifications.Salaire.Gear.GearFacts

/-!
Tender the pin for salary contract.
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

def pod : Pod g.studio Z (k.load g a) where
  ok := c.ok a
  row := c.row k a
  μ q z := k.mass g a q * r.earn (k.width g a q) (c.due a q) z
  pin q := peg (H := g.studio.heart) (k.link g a q) (c.insert k a q)

structure Tender : Prop where
  inst : g.Installed
  valid : c.Valid k
  fund : c.Fund k r
  av : Availability U g.p
  pilot : ∃ (B : g.Metal) (d : g.Frame B) (s : ℝ), B.Good s ∧ c.Tracks k a d f

namespace Tender
variable {c k a f r} (t : c.Tender k a f r)
include t

lemma staff : Staffed x U m Y := by
  obtain ⟨_, _, h⟩ := t.inst.canopy; exact h.year

lemma head : g.head.Valid Y := by
  obtain ⟨_, _, h⟩ := t.inst.canopy; exact h.head

lemma live {q} (h : c.ok a q) : g.live (k.load g a) q :=
  k.live_load g (t.valid.live h)

lemma amount {q} (h : c.ok a q) :
    c.wage.Amount r (k.width g a q) (c.due a q) (k.joint g a q) (k.mass g a q) := by
  obtain ⟨_, sw⟩ := k.wave g a t.staff (t.head.bright (t.valid.live h)).1
  exact t.fund.pays.amount (t.valid.pose h) sw

lemma mono {q} (h : c.ok a q) : Mor.Monic (k.link g a q) := by
  obtain ⟨_, _, w⟩ := t.inst.canopy
  exact k.link_mono a w (t.valid.live h)

lemma pin_seq {q} (h : c.ok a q) :
    (c.pod k a r).pin q ≫ₐ k.link g a q = c.insert k a q := by
  obtain ⟨B, d, _, good, track⟩ := t.pilot
  obtain ⟨i, hi⟩ := track _ h (t.live h)
  unfold link at hi
  rw [← Category.assoc] at hi
  exact peg_seq (H := g.studio.heart) (t.mono h) _ (pinch_range good _ i hi)

lemma pilot_pin :
    ∃ (B : g.Metal) (d : g.Frame B) (s : ℝ), B.Good s ∧ ∀ q h, c.ok a q → (c.pod k a r).Pins d f q h := by
  obtain ⟨B, d, _, good, track⟩ := t.pilot
  refine ⟨B, d, _, good, fun q _ h => ?_⟩
  obtain ⟨i, hi⟩ := track _ h (t.live h)
  unfold link at hi
  rw [← Category.assoc] at hi
  exact ⟨i, pinch good (t.mono h) _ i hi⟩

lemma from_issuable (s : (c.pod k a r).Issuable f) : c.Issuable k a f := by
  obtain ⟨T, cash, s⟩ := s
  refine ⟨T, cash, ?_⟩
  intro B _ good d q h live
  obtain ⟨i, hi⟩ := s good d q live h
  refine ⟨i, ?_⟩
  rw [← t.pin_seq h]
  unfold link
  erw [← Category.assoc, ← hi, Category.assoc, ← Functor.map_comp]
  rfl

end Tender
end Contract
end Salaire

end OAI.NumberTheory.Langlands.LatticeModifications
