module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Haven

/-! Dose criterion on the S side. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open Cuisine Emission

open Tube Atoll

variable {I J Z : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {T : Type} {l : Filter T} {H : Heart}

namespace Haven
open _root_.CategoryTheory DG

variable {x : Haven K I Z} {y : Haven K J Z}
variable {X : x.h.X ⟶ y.h.X} {k : Perch.Core X}
variable {d : Unit → ℕ}




abbrev Leg (d : Unit → ℕ) := Probe.Line ℚ d
variable {σ} {p : x.h.tX.Pencil d σ} {σ'} {p' : y.h.tX.Pencil d σ'}

structure Stroke (x : Haven K I Z) {σ} (p : x.h.tX.Pencil d σ) where
  step {i j : Leg d} (f : i ⟶ j) : x.h.Step (p.f.obj i) (p.f.obj j)
  acts {i j} (f : i ⟶ j) : (step f).arrow = p.f.map f

variable {u : x.L.Fife l H} {u' : y.L.Fife l H}
variable {g : Gate u.tube u'.tube}

def Spot (k : Perch.Core X) (p : x.h.tX.Pencil d σ) (p' : y.h.tX.Pencil d σ')
    (v : k.J.Obj) (i : Leg d) :=
  x.Hot (k.map.obj v) (p.f.obj i) ∧ y.Hot (k.bend.obj v) (p'.f.obj i)

structure Pillar (g : Gate u.tube u'.tube)
    (k : Perch.Core X) (s : x.Stroke p) (s' : y.Stroke p')
    (a : x.L.Grain) (b : y.L.Grain) where
  pulse {v i} (h : Spot k p p' v i) : Pulse g (x.pointS u a (k.map.obj v) (p.f.obj i))
    (y.pointS u' b (k.bend.obj v) (p'.f.obj i))

  wire {v w} (e : k.J.edge v w) {i} (h : Spot k p p' v i) (j : Spot k p p' w i) :
    (pulse h).Move (pulse j) (x.start (k.map.map e) _ a)
      (y.start (k.bend.peg e) _ b) (y.start (k.bend.num e) _ b)
  horiz {v} {i j} (f : i ⟶ j) (h : Spot k p p' v i) (r : Spot k p p' v j) :
    Carry (pulse h).iso (pulse r).iso
      (u.tube.stroke (x.turn (k.map.obj v) (s.step f) a))
      (u'.tube.stroke (y.turn (k.bend.obj v) (s'.step f) b))

variable {s : x.Stroke p} {s' : y.Stroke p'}

def HotTicks (x : Haven K I Z) {σ} (p : x.h.tX.Pencil d σ) :=
  ∀ v, ∀ᶠ i in Drape.lineHigh d, x.Hot v (p.f.obj i)

abbrev Pillar.dose (c : Pillar g k s s' x.t.sat y.t.sat) (h : x.HotTicks p) (j : y.HotTicks p') :
    x.t.DoseS y.t g k p p' where
  ok := Spot k p p'
  high _ := (h _).and (j _)
  hot _ _ := And.left
  hot' _ _ := And.right
  pulse _ _ := c.pulse
  wire e := Eventually.of_forall fun _ h j => by
    rw [start_spur,start_spur,start_spur]; exact c.wire e h j
  horiz v _ _ f h j :=
    ⟨_,y.stop _,_, s.acts f, (Category.id_comp _).trans (s'.acts _).symm, by
      rw [turn_heel, turn_heel, turn_heel, still]
      exact (Pulse.move_id ..).mpr (c.horiz f h j)⟩


abbrev Pillar.shift {a a' : x.L.Grain} {b b' : y.L.Grain}
    (m : Wharf.NudgeS u false a a') (n : Wharf.NudgeS u' false b b')
    (c : Pillar g k s s' a' b') : Pillar g k s s' a b where
  pulse h := (c.pulse h).adjust (m.slip (x.on h.1)) (n.slip (y.on h.2))
  wire e _ h j := (c.wire e h j).adjust
    (m.rides _ _ (x.branch_spin _ _))
    (n.rides _ _ (y.branch_spin _ _)) (n.rides _ _ (y.branch_spin _ _))
  horiz f h j :=
    Carry.trans (m.rides (x.on h.1) (x.on j.1) (x.curve_spin _ _))
      ((c.horiz f h j).trans (Carry.symm (n.rides _ _ (y.curve_spin _ _))))

