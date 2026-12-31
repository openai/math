module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.ForwardAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Stock
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TangentAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.CoreAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermExactAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Floating
public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSplit

import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage.Collect
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Weave
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage.Extract
import OAI.NumberTheory.Langlands.Base.Coherent

import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage.Rudder
import OAI.NumberTheory.Langlands.ConnectorSplitting
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.SampleAction
import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ActQuotient
import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.NumberTheory.Langlands.WireSys.OfCategoryComplete

/-!
# Scalar cocycle splitting on the full tower delivers the rudder
-/

noncomputable section

open Set MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage

open ArithmeticIntersections
open scoped Ac
open Arith

variable (d : Stage)

variable {Z : Type*} [Group Z] (D : d.wires.SubRightAct Z) (π : Z →* TimeGroup Unit)

structure Crew : Prop where
  quotient : D.QuotientAction d.scalar.D π
  split (a : d.wires.Label d.double d.Gauge) :
    d.wires.IsCocycle d.spindle a → d.scalar.D.sub.HasLabel a →
    ∃ u, d.wires.Splits d.spindle a u ∧ D.sub.HasLabel u

variable {d D π}

theorem scalar_drives (d : Stage) [d.Stable] :
    d.Drives d.scalar.D (fun z => z.1.toAdd) :=
  fun {_ _} h =>
    ⟨(d.action.D_mem _).2 h.core, fun z => (d.action.D_eval ..).trans (h.shift z.1.toAdd)⟩

theorem Crew.drives [d.Stable] (g : d.Crew D π) :
    d.Drives D (fun z => (π z).1.toAdd) :=
  fun {_ _} h =>
    let a := d.scalar_drives h
    ⟨g.quotient.sub_le a.1, fun z => (g.quotient.eval z a.1).trans (a.2 _)⟩

namespace Chart

variable {c : d.Chart} {t s : ℝ} {x y : d.Vessel D} {a : d.Lifted D}
  [D.sub.sys.Attained]


theorem Edge.cocycle (h : c.Edge t t a) :
    D.sub.sys.IsCocycle d.spindle a :=
  ⟨d.spindle_pos,h.triangle h h (d.short _) (d.short _) (d.short _)⟩

theorem Edge.cross (h : c.Edge t s a) :
    c.Leg t s x y ↔ a = x.cross y := by
  rw [leg_edge h]
  exact ⟨fun l => l.unique (x.hasMul_cross y), fun e => e ▸ x.hasMul_cross y⟩

theorem Edge.splits (h : c.Edge t t a) :
    c.Leg t t x x ↔ D.sub.sys.Splits d.spindle a x := h.cross

variable [d.Stable] (g : d.Crew D π)
include g

theorem Edge.canSplit (h : c.Edge t t a) : D.sub.sys.CanSplit d.spindle a := by
  have label : d.scalar.D.sub.HasLabel (D.sub.incl.label a) := by
    have hm : d.scalar.D.sub.HasLabel (X := d.double) (c.move t t) :=
      fun E => (Drives.move d.scalar_drives c (d.short _) E).1
    change d.scalar.D.sub.HasLabel (X := d.double) (pass a)
    have e : pass a = (c.move t t)⁻¹ := by
      unfold Edge pass at h
      rw [← h,Meter.push_inv,inv_inv]
    exact e ▸ hm.inv
  obtain ⟨u,hu,l⟩ := g.split _ (h.cocycle.emb _) label
  exact (WireSys.Sub.canSplit_iff_of_splits hu d.spindle_pos).mpr l

theorem rudder : c.Rudder D where
  init := by
    obtain ⟨a,h⟩ := edge (c := c) g.drives (d.short 0)
    obtain ⟨x,hx⟩ := h.canSplit g
    exact ⟨x,h.splits.mpr hx⟩
  hop {t s} ts {x} hx := by
    obtain ⟨p,hp⟩ := edge (c := c) g.drives (d.short t)
    obtain ⟨q,hq⟩ := edge (c := c) g.drives (d.short s)
    obtain ⟨r,hr⟩ := edge (c := c) g.drives ts
    have a : D.sub.sys.Connects d.spindle d.spindle p q r :=
      ⟨hp.triangle hr hr (d.short _) ts ts, hr.triangle hq hr ts (d.short _) ts⟩
    obtain ⟨y,hy⟩ := hq.canSplit g
    obtain ⟨z,hz,_⟩ := a.existsUnique_shift (hp.splits.mp hx) hy d.spindle_pos d.spindle_pos
    refine ⟨y.shift z⁻¹,hq.splits.mpr (hy.shift _),hr.cross.mpr ?_⟩
    simpa using hz.trans ((x.shift z).cross_shift y z⁻¹).symm
  shift {t} _ _ hx hy := by
    obtain ⟨p,h⟩ := edge (c := c) g.drives (d.short t)
    obtain ⟨z,hz⟩ := (h.splits.mp hx).exists_shift (h.splits.mp hy) d.spindle_pos
    exact ⟨z,hz.symm⟩

end Chart

variable [EvalRank] [TangentAPI] [GermExactAPI] [FloatingAPI] [CoreAPI]

theorem facing [TopologicalSpace Z] [IsTopologicalGroup Z]
    [D.sub.sys.Attained] (cont : D.IsContinuous)
    (g : d.Crew D π)
    (ontime : Continuous (fun z => (π z).1.toAdd))
    (v : d.scalar.Valid 1) :
    d.Faces D (fun z => (π z).1.toAdd) := by
  have := d.stable_of_action v.action
  have := windowUp
  have := weave
  have := d.visible
  obtain ⟨c⟩ := d.exists_chart
  exact (Chart.rudder (c := c) g).faces g.drives cont ontime (fun _ _ => by rw [map_mul]; rfl)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose

open ArithmeticIntersections FundamentalCurve
open Arith

/-- Final deduction of pose recovery, conditional on upstream APIs. -/
public theorem finish
    [Stock] [EvalRank] [TangentAPI] [GermExactAPI] [FloatingAPI] [CoreAPI]
    [TowerAPI] [SplitLevelAPI] :
    Result := by
  intro B _ _ T _ M V _ _ _ _ _ _ _ L c v
  obtain ⟨shape⟩ := Shape.exists_shape (v.valid 0).bw (v.valid 0).short
  let d : Stage := {
    R := B.R
    P := B.P
    pv := Stock.places _ _
    M := M
    V := V
    L := L
    c := c
    v := v
    g := shape }
  have valid : d.scalar.Valid 1 :=
    let h := B.scalar_isLevel
    PrimeMotion.Valid.sample (a := B.P.scalarMotion)
      ⟨Stock.places _ _,h.retained_mem,h.continuous_h _,h.measurable_h⟩ h.horizon
  let π : T.Z →* TimeGroup Unit := TimeGroup.scalar.toMonoidHom
  have g : d.Crew T.D π :=
    ⟨T.quotient_scalar,fun _ => T.split⟩
  have : T.D.sub.sys.Attained := T.complete.attained
  have face : d.Faces T.D (fun z => (π z).1.toAdd) :=
    Stage.facing (D := T.D) T.complete.continuous g
      (continuous_ofAdd.comp continuous_fst) valid
  obtain ⟨γ,o,k,m,w⟩ := face
  exact ⟨γ,o,k,m,fun p hp e z tan => w p hp e z (tan d.panWire)⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose
