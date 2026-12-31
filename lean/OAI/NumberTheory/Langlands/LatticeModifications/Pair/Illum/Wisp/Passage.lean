module
public import OAI.NumberTheory.Langlands.LatticeModifications.Tale.Era
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Equinox
public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Parley

/-!
# Reading an installed vertex through actual wires

An evaluation knows its wire at any live seed (e.g. W when live)
and at the attachment of any spectator from the years. We want a comparison square there.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Wisp

open DG _root_.CategoryTheory Supply PIT Emission Bonus
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
  {f : Starlight} {F : Face} {c : Seal.Mode} {D₀ : Tale.Dress f U F c}

/-- A pattern of measurements in this Era, even with replacement gears. -/
structure Pattern (d : Tale.Dress f U F c) where
  bound : d.O.fol.Bound
  ready : d.gauge.Ready

abbrev Pattern.gauge (_g : Pattern D₀) := D₀.gauge

/-- Using Legacy pattern. -/
abbrev find {m : f.records I} (g : StarFinder f U F m c) :
    Pattern (Tale.Dress.plain f U F m c) := ⟨g.bound,g.ready⟩

variable (g : Pattern D₀)

local notation "O" => D₀.O


abbrev port (_g : Pattern D₀) : Bonus.Port f.K (f.S.theme I) :=
  ⟨D₀.y,U,F,D₀.m⟩

local notation "P" => port g
local notation "M" => Bonus.Port.M P
local notation "r" => g.gauge
local notation "E" => f.see U
abbrev threads (_g : Pattern D₀) := (O).fol.thread
local notation "τ" => threads g


abbrev root : (P).V := (O).root.1

abbrev seat (j : (P).V) (b : τ) : (P).V := ((O).fol.plus ((P).key j) b).1

abbrev stamp (t : Sheet (M).N Idle) (j : (P).V) :=
  (P).bill.plate ((P).key j) t

abbrev bill (t : Sheet (M).N Idle) (j : (P).V) :=
  (P).bill.reader.obj (stamp g t j)

abbrev move {i j : (P).V} (d : (P).Shot i j) (t : Sheet (M).N Idle) :
    bill g t i ⟶ bill g t j :=
  (P).bill.reader.map _ _
    ((P).bill.stampMX (i := (P).key i) (j := (P).key j) d.mx t)

theorem good : (r).ink.Good 1 :=
  g.ready.tails.toGood.withView (AF.scales_id _)

set_option backward.isDefEq.respectTransparency.types false in
/-- One packet's evaluation with a calibration frame at live vertices.
`seen` is at metal level; we will use its `H0`. -/
structure Line extends WhFull.Point P c (r).ink where
  edge {i j : (P).V} (d : (P).Old i j) (h : live i) (k : live j) :
    gear.h.map ((P).due c d) ≫ (frame j k).hom =
      (frame i h).hom ≫ (r).ink.up.map (move g d.shoot sheet)
  bound j : live j → ∃ N, ∀ᶠ i in U.f,
    ((M).bench i).rank ((M).value (stamp g sheet j).box i) ≤ N
  seat_live j b : live j → live (seat g j b)

namespace Line

variable {g} (x : Line g)

abbrev Γ : AF (O).C.ac (f.E U) :=
  x.gear.ac.seq (r).Y.H0

/-- A comparison, after taking H0. -/
def induced (y : Line g) (p : x.seen ≅ y.seen) : AI x.Γ y.Γ :=
  AI.post (F := x.gear.ac) (G := y.gear.ac)
    ⟨fun z => acIso (p.app z),fun f => p.hom.naturality f⟩ (r).Y.H0

abbrev thread (j) (h : x.live j) : τ :=
  ⟨_, x.bound j h⟩

abbrev wire (j) (h : x.live j) : f.A U := f.via U (x.thread j h)

/-- Read calibration into the raw bill, taking H0 and using mint settlement. -/
def value (j) (h : x.live j) :
    IsoA (x.Γ ((P).earned c j)) (bill g x.sheet j) :=
  ((r).Y.H0.iso (acIso (x.frame j h))).trans (g.ready.tails.settle.app _)

abbrev row (j) (h : x.live j) :
    IsoA (bill g x.sheet j) ((E) (x.wire j h)) :=
  (f.setting U).plan.totalIso _ ((f.setting U).ok (x.thread j h))

def snap (j) (h : x.live j) :=
  (x.value j h).trans (x.row j h)


section
variable (j : (port g).V) (h : x.live j)

/-- Identify evaluation on the seed with the seen wire. -/
abbrev read : IsoA ((E) (x.wire j h)) (x.Γ ((P).earned c j)) :=
  (x.snap j h).symm

variable (b : threads g)

/-- Annual wire regrouping for attaching the spectator b. -/
def rollout :
    IsoA (x.thread j h ⊗ₒ b)
      (x.thread (seat g j b) (x.seat_live j b h)) :=
  Bench.Thread.iso _ _ fun i =>
    Rollout.step M i ((P).bill.stamp.batch i) (j.val.atom i)
      (b.1 i) (x.sheet.box i)

def step : IsoA (x.wire j h ⊗ₒ f.via U b) (x.wire (seat g j b) (x.seat_live j b h)) :=
  ((f.via U).mul _ b).trans ((f.via U).iso (x.rollout j h b))

/-- Identify the installed vertex with the seen wire times spectator. -/
def installed :
    IsoA ((E) (x.wire j h ⊗ₒ f.via U b)) (x.Γ ((P).earned c (seat g j b))) :=
  ((E).iso (x.step j h b)).trans (x.read _ (x.seat_live j b h))

end

/-- Wire reading of the comparison. -/
def change (y : Line g) (p : AI x.Γ y.Γ) (j) (h : x.live j) (k : y.live j) :
    IsoA ((E) (x.wire j h)) ((E) (y.wire j k)) :=
  (x.read j h).trans ((p.app _).trans (y.read j k).symm)


def shift (y : Line g) (p : AT x.Γ y.Γ) (j) (h : x.live j) (k : y.live j) :
    Mor ((E) (x.wire j h)) ((E) (y.wire j k)) :=
  (x.read j h).hom ≫ₐ p.app _ ≫ₐ (y.read j k).inv

def Agrees (y : Line g) (e : Spool f U) (p : AI x.Γ y.Γ) : Prop :=
  ∀ j h k (b : τ),
    (x.installed j h b).hom ≫ₐ (p.app _).hom =
      e.toEcho.A.wr (x.change y p j h k).hom (f.via U b) ≫ₐ (y.installed j k b).hom

end Line

section Home

abbrev sight : WhFull.Line P c (r).ink := g.ready.chart

@[implicit_reducible]
def legacy (p : (O).Token) : Line g where
  toPoint := WhFull.home (sight g) p
  edge d h k := g.ready.chart.naturality ((P).horizon d) p h k
  bound _ := g.bound _ p
  seat_live _ _ h := h

end Home
end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Wisp

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Wisp

open DG Supply
open scoped Ac

variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
  {f : Starlight} {F : Face} {m : f.records I} {c : Seal.Mode}
  (g : StarFinder f U F m c) {a : (f.bare U F m c).Scope} (i : a.Eye)

example : (legacy (find g) i.p).Γ = g.focus.Γ i.p := rfl
example : (legacy (find g) i.p).wire (root (find g)) i.live = g.lens.wire i := rfl

theorem legacy_installed (b : threads (find g)) :
    (legacy (find g) i.p).installed (root (find g)) i.live b = g.installed i b := rfl
theorem legacy_read :
    ((legacy (find g) i.p).read (root (find g)) i.live).hom = (g.lens.read i).hom := rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Wisp
