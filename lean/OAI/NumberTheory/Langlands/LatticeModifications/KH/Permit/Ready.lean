module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Salary
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.HarborOpen
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Coat
import OAI.NumberTheory.Langlands.LatticeModifications.KH.Post
import OAI.NumberTheory.Langlands.LatticeModifications.Bill
import OAI.NumberTheory.Langlands.LatticeModifications.KH.Permit.Draught

/-!
# KH activation: local closure
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.KH
open Supply PIT Emission Filter Lander _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place
open scoped _root_.Topology Ac

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  {h : m.Warranty s l H}
  {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I}

variable [Serre.Available.{0}] [PrintedKit] [SprintKit] {D : Daylight S} {c : Census}

theorem Permit.posted (P : Permit D c h) : Post D (c.emblem l) h := by
  apply P.post
  intro r sound A C W cat valid plain
  simp only [Graded.book,dite_eq_left cat.add]
  exact P.warm.ready.bill_cat sound (PrintedKit.written P.warm.ready _ sound) cat valid plain

theorem Permit.opening [OpenWater] (P : Permit D c h) (coat : Coat D h)
    (r : Runway D (c.emblem l) h) :
    KioskPlus D (c.emblem l) h where
  points := coat.points P
  finUp := P.finUp coat
  tranche := r.tranche
  lock := r.lock


end OAI.NumberTheory.Langlands.LatticeModifications.KH
