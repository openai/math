module

public import OAI.NumberTheory.Langlands.AcToCategory
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Lot
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Reel
public import OAI.NumberTheory.Langlands.LatticeModifications.Roll.Roll
public import OAI.NumberTheory.Langlands.ULPlan.Total

/-!
# Rigging: positive sensing on seed generators

Given test objects, a rig specifies packet and arrow data so we can
inspect stamp × seed × test packet. A reading on such data is expressed
as a `Roll`. There is a default roll, computed by literal matrix evaluation,
in the step heart, with no filtration or fees, etc. This roll admits
a rather automatic comparison for compatible rigging across a projector.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission
open _root_.CategoryTheory Filter DG PIT
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J : Type}
variable {D : Type} [AddCommGroup D]

variable {x : Lot K I} {y : Lot K J} {b : x.U.Branch y.U} {eff : D → Prop}
variable {T : Type} [SmallCategory T]

structure Rig (x : Lot K I) (eff : D → Prop) (T : Type) [SmallCategory T] where
  stamp : Batch x.M.N
  reel : Reel x.M T
  live : (x.seeds eff).Obj → T → Prop

namespace Rig

variable (r : Rig x eff T)

def start (c : (x.seeds eff).Obj) := r.stamp.mul (x.grove.grain c.1).box

def packet (c : (x.seeds eff).Obj) (t : T) := (r.start c).mul (r.reel.packet t)

def boxNav (c) {t u} (f : t ⟶ u) : MX x.M (r.packet c t) (r.packet c u) :=
  MX.wl (r.start c) (r.reel.map f)

def boxEdge {c d} (e : (x.seeds eff).edge c d) (t : T) :
    MX x.M (r.packet c t) (r.packet d t) :=
  ((x.grove.mx eff e).wl r.stamp).wr (r.reel.packet t)

end Rig

abbrev Lot.plan (x : Lot K I) := Heart.plan x.U x.H

def Rig.Fits (r : Rig x eff T) : Prop :=
  ∀ c t, r.live c t → x.plan.ok (x.v.obj (r.packet c t))

variable [Serre.Available.{0}]

abbrev Lot.step (x : Lot K I) := Heart.step x.U x.H

@[instance_reducible]
def Rig.roll (r : Rig x eff T) : Roll (x.seeds eff) T x.step.C where
  live := r.live
  obj c t := x.plan.totalObj (x.v.obj (r.packet c t))
  map c _ _ f := x.plan.totalMap _ _ (x.v.map (r.boxNav c f))
  stroke e t := x.plan.totalMap _ _ (x.v.map (r.boxEdge e t))

namespace Projector

variable (P : Projector x y b)

/-- Uniform comparison of the stamp and reel. -/
def Sync (r : Rig x eff T) (s : Rig y eff T) : Prop :=
  ∀ᶠ i in x.U.f, ∀ h, let F := P.scope.foot i h
    (∃ m : F.lens.Pkt Grade, m.left = r.stamp i ∧ ∀ᶠ j in (b.over i).f, m.right j = s.stamp j) ∧
    Match F.grade (r.reel.frame i (x.v.mask i)) (fun j => s.reel.frame j (y.v.mask j))

end Projector
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
