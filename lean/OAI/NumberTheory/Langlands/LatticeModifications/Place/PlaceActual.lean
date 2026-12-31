module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mission
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Stage

/-!
# Base speaker deployment data
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Place
open Filter
open scoped _root_.Topology Ac

open ArithmeticShtukas.Showroom EN
variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
variable {B : Backdrop} {p : Nat.Primes}

/-- Armor podium. The passive wires are *not* yet centered: they may
themselves be a spine on which componentwise static EP readings run. -/
structure Podium (B : Backdrop) where
  A : Cloud
  [central : A.Central]
  [complete : LengthComplete A.C]
  R : Stage A
  emb : TFun B.N A.N
  seed : A.S.Region
  test : A.S.Region

attribute [instance] Podium.central Podium.complete

abbrev Podium.cast (d : Podium B) := d.emb.seq d.R.F

structure Actual (B : Backdrop) (p : Nat.Primes) extends Podium B where
  tuner : Tuner
  geo : Geo B.K
  choir : Choir B.rates geo p
  vocal : Vocal (B.rep.seq toPodium.cast.core) geo

@[instance_reducible] def Actual.outpost (m : Actual B p) : Outpost B where
  p := p
  C := m.R.C
  cast := m.toPodium.cast
  tuner := m.tuner
  geo := m.geo
  choir := m.choir
  vocal := m.vocal

end OAI.NumberTheory.Langlands.LatticeModifications.Place
