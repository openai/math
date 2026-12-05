module

public import Mathlib.Data.Fintype.Sum
public import OAI.Yamabe.Surgery.BlockLabels
public import Mathlib.Topology.Instances.AddCircle.Real

namespace OAI

/-!
# Corner combinatorics

Sector labels come in five fans. The exceptional fan is a half-fan.
To develop its normal plane and record its order-two holonomy it is
convenient to develop *twice around* it. The resulting developed sectors
are indexed by twenty petals, forming complete fans.
-/

@[expose] public section
namespace Yamabe.Surgery

namespace Sector

/-- Integral frame in the momentum plane, sending global coordinates
to local sector coordinates. `sign` records the running sign, necessarily
negative after going once around the half-fan. -/
structure Frame where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  sign : ℤ
deriving DecidableEq

structure SectorFrame where
  fan : Fin 5
  frame : Frame

open Seam in
def sectorFrame (s : Sector) : SectorFrame :=
  six
    (triple ⟨0, ⟨1,0,0,1,1⟩⟩ ⟨0, ⟨0,-1,1,0,-1⟩⟩ ⟨1, ⟨1,0,0,1,1⟩⟩)
    (triple ⟨0, ⟨0,1,-1,0,-1⟩⟩ ⟨1, ⟨-1,-1,1,0,-1⟩⟩ ⟨2, ⟨1,0,0,1,1⟩⟩)
    (triple ⟨1, ⟨0,1,-1,0,-1⟩⟩ ⟨3, ⟨1,0,0,1,1⟩⟩ ⟨4, ⟨1,0,0,1,1⟩⟩)
    (triple ⟨3, ⟨0,-1,1,-1,1⟩⟩ ⟨0, ⟨-1,0,0,-1,-1⟩⟩ ⟨1, ⟨-1,0,0,-1,-1⟩⟩)
    (triple ⟨3, ⟨-1,1,0,-1,-1⟩⟩ ⟨2, ⟨-1,1,-1,0,1⟩⟩ ⟨3, ⟨0,1,-1,0,1⟩⟩)
    (triple ⟨2, ⟨0,-1,1,-1,-1⟩⟩ ⟨1, ⟨0,-1,1,1,-1⟩⟩ ⟨4, ⟨0,1,-1,0,1⟩⟩)
    s.edge s.cuff

def fan (s : Sector) : Fin 5 := s.sectorFrame.fan
def frame (s : Sector) : Frame := s.sectorFrame.frame

def first (k : Fin 5) : Sector :=
  match k.val with
  | 0 => ⟨⟨false,0⟩,0⟩
  | 1 => ⟨⟨false,0⟩,2⟩
  | 2 => ⟨⟨false,1⟩,2⟩
  | 3 => ⟨⟨false,2⟩,1⟩
  | _ => ⟨⟨false,2⟩,2⟩

@[simp] theorem fan_first : ∀ k, (first k).fan = k := by decide
@[simp] theorem fan_next : ∀ s : Sector, s.next.fan = s.fan := by decide

end Sector

inductive DevelopedSector where
  | base (s : Sector)
  | extra0
  | extra1
deriving DecidableEq, Inhabited

namespace DevelopedSector

instance : Fintype DevelopedSector :=
  Fintype.ofEquiv (Sector ⊕ Bool) {
    toFun
      | .inl s => base s
      | .inr false => extra0
      | .inr true => extra1
    invFun
      | base s => .inl s
      | extra0 => .inr false
      | extra1 => .inr true
    left_inv := by rintro (_|(_|_)) <;> rfl
    right_inv := by intro x; cases x <;> rfl }

instance (P : DevelopedSector → Prop) [DecidablePred P] : Decidable (∀ x, P x) :=
  decidable_of_iff ((∀ s, P (base s)) ∧ P extra0 ∧ P extra1)
    ⟨fun h => by
      rintro (_|_|_)
      · exact h.1 _
      · exact h.2.1
      · exact h.2.2,
      fun h => ⟨fun _ => h _, h _, h _⟩⟩

def sector : DevelopedSector → Sector
  | base s => s
  | extra0 => Sector.first 4
  | extra1 => (Sector.first 4).next

def fan (p : DevelopedSector) : Fin 5 := p.sector.fan

def first (k : Fin 5) : DevelopedSector := base (Sector.first k)

def next : DevelopedSector → DevelopedSector
  | base s =>
    if s = (Sector.first 4).next then extra0 else base s.next
  | extra0 => extra1
  | extra1 => first 4

def prev : DevelopedSector → DevelopedSector
  | base s => if s = Sector.first 4 then extra1 else base s.prev
  | extra0 => base (Sector.first 4).next
  | extra1 => extra0

@[simp] theorem sector_base (s : Sector) : (base s).sector = s := rfl
@[simp] theorem fan_base (s : Sector) : (base s).fan = s.fan := rfl
@[simp] theorem prev_next : ∀ p : DevelopedSector, p.next.prev = p := by decide
@[simp] theorem next_prev : ∀ p : DevelopedSector, p.prev.next = p := by decide
@[simp] theorem sector_next : ∀ p : DevelopedSector, p.next.sector = p.sector.next := by decide
@[simp] theorem sector_prev : ∀ p : DevelopedSector, p.prev.sector = p.sector.prev := by decide
@[simp] theorem sector_first (k : Fin 5) : (first k).sector = Sector.first k := rfl
@[simp] theorem fan_first (k : Fin 5) : (first k).fan = k := Sector.fan_first k
@[simp] theorem fan_next : ∀ p : DevelopedSector, p.next.fan = p.fan := by decide
@[simp] theorem fan_prev : ∀ p : DevelopedSector, p.prev.fan = p.fan := by decide

theorem exceptional_cases :
    ∀ p : DevelopedSector, p.fan = 4 → p = first 4 ∨ p = (first 4).next ∨ p = extra0 ∨ p = extra1 := by
  decide

def opposite (p : DevelopedSector) : DevelopedSector := if p.fan = 4 then p.next.next else p

@[simp] theorem sector_opposite : ∀ p : DevelopedSector, p.opposite.sector = p.sector := by decide
@[simp] theorem fan_opposite : ∀ p : DevelopedSector, p.opposite.fan = p.fan := by decide
@[simp] theorem opposite_opposite : ∀ p : DevelopedSector, p.opposite.opposite = p := by decide

theorem opposite_ne : ∀ p : DevelopedSector, p.fan = 4 → p.opposite ≠ p := by decide

theorem steps : ∀ p q : DevelopedSector, p.fan = q.fan →
    p = q ∨ p.next = q ∨ q.next = p ∨
    p.next.next = q ∨ q.next.next = p := by decide

private theorem reach_steps : ∀ p q : DevelopedSector, p.fan = q.fan →
    p = q ∨ p.next = q ∨ p.next.next = q ∨
    p.next.next.next = q ∨ p.next.next.next.next = q := by decide

/-- Induct around the given fan. -/
theorem walk {k : Fin 5} {P : DevelopedSector → Prop}
    (step : ∀ p : DevelopedSector, p.fan = k → P p → P p.next)
    {p q : DevelopedSector} (hp : p.fan = k) (hq : q.fan = k) (h : P p) : P q := by
  rcases reach_steps p q (hp.trans hq.symm) with rfl|rfl|rfl|rfl|rfl
  all_goals
    repeat' first
    | exact h
    | refine step _ (by simpa only [fan_next] using hp) ?_

end DevelopedSector
end Yamabe.Surgery

end
end OAI

namespace OAI

@[expose] public section
noncomputable section
namespace Yamabe.Surgery

/-- First and second cuffs, (momentum, angle) in each. -/
abbrev CornerCoord := (ℝ × UnitAddCircle) × (ℝ × UnitAddCircle)

namespace CornerCoord

/-- Holonomy after once around the exceptional corner. -/
def deck (x : CornerCoord) : CornerCoord :=
  ((-x.1.1,x.1.2),(-x.2.1,x.2.2 + (↑((1:ℝ)/2) : UnitAddCircle)))

/-- The core torus (or its preimage). -/
def OnCore (x : CornerCoord) : Prop := x.1.1 = 0 ∧ x.2.1 = 0

def InQuadrant (x : CornerCoord) : Prop := 0 ≤ x.1.1 ∧ 0 ≤ x.2.1

def box (r : ℝ) : Set CornerCoord := {x | |x.1.1| < r ∧ |x.2.1| < r}

end CornerCoord

namespace Sector

def turn (s : Sector) (x : CornerCoord) : CornerCoord :=
  ((x.2.1 - s.edge.twist s.cuff * x.1.1, s.edge.sign • x.2.2),
   (-x.1.1, (-s.edge.sign) • (x.1.2 + s.edge.twist s.cuff • x.2.2)
      + (↑(s.edge.shift s.cuff) : UnitAddCircle)))

def Frame.adj (f : Frame) : Frame := ⟨f.d,-f.b,-f.c,f.a,f.sign⟩

def Frame.act (f : Frame) (x : CornerCoord) : CornerCoord :=
  ((f.a*x.1.1 + f.b*x.2.1, f.sign • (f.d • x.1.2 - f.c • x.2.2)),
   (f.c*x.1.1 + f.d*x.2.1, f.sign • (f.a • x.2.2 - f.b • x.1.2)))

end Sector

namespace DevelopedSector

def develop (p : DevelopedSector) (x : CornerCoord) : CornerCoord :=
  p.sector.frame.act <| match p with
    | .base _ => x
    | _ => CornerCoord.deck x

def undevelop (p : DevelopedSector) (x : CornerCoord) : CornerCoord :=
  let y := p.sector.frame.adj.act x
  match p with
  | .base _ => y
  | _ => CornerCoord.deck y

end DevelopedSector
end Yamabe.Surgery

end

end

end OAI
