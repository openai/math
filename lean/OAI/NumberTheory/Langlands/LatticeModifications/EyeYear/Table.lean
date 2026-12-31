module

public import OAI.NumberTheory.Langlands.LatticeModifications.EyeYear.File
public import OAI.NumberTheory.Langlands.LatticeModifications.EyeYear.Audit
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Filament
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Sparse
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Assay

@[expose] public noncomputable section

/-! # Annual BP file through any swarm at this station -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.EyeYear

open Filter Supply PIT
open scoped Ac Topology

set_option backward.isDefEq.lazyProjDelta false

open Emission Oriel

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records}

variable (x U F m)

/-- BP verification material for this station. -/
structure Annex : Prop where
  ok {q : Batch (x.machine m).N} {w} :
    Swarm (m.station U F) w q → Ok U m q
  forms {q : Batch (x.machine m).N} {w} :
    Swarm (m.station U F) w q →
    Receipts.Valid U (Office.forms (x.machine m) q)
  file {q : Batch (x.machine m).N} {g : Stamping q} {w r}
    (h : Floats (m.station U F) w g)
    (v : Receipts.Valid U r) : File U F w g r

end OAI.NumberTheory.Langlands.LatticeModifications.EyeYear

/-! # Register of positive tests -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.EyeYear

open Filter Supply PIT
open scoped Ac Topology

set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory DG Lab Probe Emission XP Oriel

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records}

variable (x U F m)

abbrev label := (bare x U F m).test.label
abbrev peak (w) (p) := (port U F m (x := x) w p).tag.width

/-- Station credential. -/
structure Register : Prop extends Annex x U F m where
  full (i) : (x.lamp m i).Balanced
  audit (w) (p) : Audit (bare x U F m) w p
  filament (z : F → ℚ) :
    ∃ p : Filament x U F m, label x U F m p.pkt = z ∧
      (bare x U F m).test.rank p.pkt = 1 ∧
      (0 ≤ z → ∀ᶠ i in U.f, (p.text i).Plain)
  assay : ∃ Y : Mint (bare x U F m).studio.heart, Y.Good 1
  sight {Y : Mint (bare x U F m).studio.heart} {r} (h : Y.Good r) (c) :
    Nonempty ((bare x U F m).studio.Sightline F.cone c Y)

variable {x U F m}

lemma roll_live (w) (p) :
    (bare x U F m).roll.live w p ↔ F.White (peak x U F m w p) := Iff.rfl

end OAI.NumberTheory.Langlands.LatticeModifications.EyeYear

/-! # Record table -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.EyeYear

open Filter Supply PIT
open scoped Ac Topology

set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory DG Lab Probe Emission XP Oriel

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {t : Narrow x} {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}

variable (t U F a m)

/-- Record credential of arbitrary yaw. -/
structure Table : Prop extends Register x U F m where
  create {c : Seal.Mode} (hc : c.up) (z : Seal.Mode) (w) (y) (hy : 0 ≤ y) :
    ∃ (B : (x.venue U c F m).C.Obj) (f : B ⟶ ((x.scene U F m).gen c).obj w),
      Wh t U F a m c z w y f
  unique {c z z' w y B B'}
    {f : B ⟶ ((x.scene U F m).gen c).obj w} {g : B' ⟶ ((x.scene U F m).gen c).obj w} :
    Wh t U F a m c z w y f → Wh t U F a m c z' w y g → Same f g
  sees {c z w y B} {f : B ⟶ ((x.scene U F m).gen c).obj w}
    (hw : Wh t U F a m c z w y f)
    {Y : Mint (bare x U F m).studio.heart} {r} (h : Y.Good r)
    (S : (bare x U F m).studio.Sightline F.cone c Y) (p) :
    RecordsAt t U F a m c w y f Y S p
  high (w y) (hy : 0 ≤ y) :
    ∀ᶠ z in atTop, ∀ p, label x U F m p = z →
      Live F a (peak x U F m w p) y
  sparse {c z w y B} {f : B ⟶ ((x.scene U F m).gen c).obj w} (hc : c.up) (hy : 0 ≤ y) :
    Sparse t U F a m c w y f → Wh t U F a m c z w y f
  ore (y) : Nonempty (Assay t U F a m y)

class Atlas : Prop where
  bare [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {b s d} :
    x.Age U b s d F m → Register x U F m
  paid [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {t : Narrow x} {a b s} :
    t.Backed U F a m b s → Table t U F a m

end OAI.NumberTheory.Langlands.LatticeModifications.EyeYear
