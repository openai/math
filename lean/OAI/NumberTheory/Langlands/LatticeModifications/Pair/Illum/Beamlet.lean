module
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Ruler
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Lens
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.GridAPI

/-! # Single-axis ruler and the band it prints -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


open DG
variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {F : Face} {m : f.records I}
variable {O : Objective (f.years I) U F m}
open _root_.CategoryTheory Probe

/-- A one-dimensional ruler with passive movement. -/
structure Beamlet (O : Objective (f.years I) U F m) (d : ℕ) where
  s : Lab.Stencil Unit O.ι
  ruler : Ruler ((f.years I).machine m) O.D (Line ℚ (one d))
  calibr : ruler.Calibrated O.edict s
  quiet {x y} (h : x ⟶ y) : MX.Uses U (fun _ => ⊥) (ruler.reel.map h)

namespace Beamlet
variable {d : ℕ} (t : Beamlet O d)
abbrev pencil := t.calibr.pencil
abbrev token (x : ℚ) : O.Token := t.pencil.f.obj (ln d x)
abbrev w (x : ℚ) := O.w (t.token x)
abbrev fee (x : ℚ) := O.fee (t.token x)

def Safe (a : O.Scope) :=
  ∀ x, 0 ≤ x → a.Allows (t.w x) (t.fee x)

variable {n : ℕ}
def SafeOn (a : O.Scope) (p : Plate d n) :=
  ∀ x : p.Point, a.Allows (t.w (p.grade x)) (t.fee (p.grade x))

variable {t} {a : O.Scope}
omit [Db.Law] in
lemma Safe.on (h : t.Safe a) (p : Plate d 0) : t.SafeOn a p :=
  fun _ => h _ (p.grade_nonneg _)

variable {p : Plate d n}

abbrev tile (h : t.SafeOn a p) (x : p.Point) : a.Eye :=
  ⟨t.token (p.grade x), t.calibr.rank _, h x⟩


variable (t)
abbrev edge (q : p.panel.Test) (k : ℕ) (j : q.Layer (k+1)) (i : q.Layer k) :=
  t.pencil.f.map (p.cross q k j i)

open scoped Classical in
/-- Choose a passive realization whenever one exists. -/
def lay {g : Focus O} (r : Lens g) (i j : a.Eye) (u : i.p ⟶ j.p) :
    Mor (r.wire i) (r.wire j) :=
  Classical.epsilon fun f' =>
    (r.read i).hom ≫ₐ (g.gauge.beam u).app O.seed =
      (f.see U).map f' ≫ₐ (r.read j).hom

@[instance_reducible]
def band {g : Focus O} (r : Lens g) (h : t.SafeOn a p) :
    (r.album a).Band p.panel where
  tile := tile h
  edge q k j i := g.gauge.beam (t.edge q k j i)
  printArrow q k j i := lay r _ _ (t.edge q k j i)

/-- The label price at height h. -/
abbrev price (h : ℚ) := t.s.route (pt (Plate.z h))

def Eligible {pad} (p : Plate d pad) (P : Price O.C) : Prop :=
  ∃ h : ℚ, 0 < h ∧ p.Ready h ∧ t.price h ∈ O.L.tube ∧
    (O.venue.P.price (t.price h)).Close P (1/1000)

end Beamlet

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
