module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage.Pan
import OAI.NumberTheory.Langlands.Meter.Pull

/-!
# Operating the relative poses on a tower of horizontals

Extract the motion representation, assuming synchronization of frames
and the torsor uniqueness at one time. We formulate the synchronization
input `Rudder` one step at a time.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage

open ArithmeticIntersections
open scoped Ac
open Arith

variable (d : Stage)

variable {Z : Type*} [Group Z] (D : d.wires.SubRightAct Z) (time : Z → ℝ)

/-- Goal of realizing tangency values. -/
def Faces [TopologicalSpace Z] : Prop :=
  ∃ (γ : Z →* (d.V ≃ₗᵢ[ℂ] d.V)) (o : d.M),
    (∀ a, Continuous (fun z => γ z a)) ∧
    (∀ z x, γ z (d.c.u x) ∈ d.sphere) ∧
    ∀ p, p ∈ d.U → ∀ e z, d.Checks D p e z → ∀ j : ℤ, time z = j * logPrime p →
      ∀ S, IsClosed S → d.c.Bound p e j S →
        ⟪d.c.u o, γ z (d.c.u o)⟫_ℂ ∈ S

abbrev Vessel := Meter (D.sub.sys.pred d.spindle) d.Gauge
abbrev Lifted := Meter (D.sub.sys.pred d.double) d.Gauge

variable {d D}

abbrev sail (x : d.Vessel D) : d.Helm := x.push (D.sub.incl.rankHom _)
abbrev pass (x : d.Lifted D) : Meter d.duo.Cut d.Gauge := x.push (D.sub.incl.rankHom _)
abbrev steer (z : Z) (x : d.Vessel D) : d.Vessel D := x.push ((D.action.act z).rankHom _)

namespace Chart
variable (c : d.Chart)

abbrev Leg (t s : ℝ) (x y : d.Vessel D) : Prop :=
  c.Thread t s (sail x) (sail y)

variable (D) in
structure Rudder : Prop where
  init : ∃ x : d.Vessel D, c.Leg 0 0 x x
  hop {t s} (ts : d.Short t s) {x : d.Vessel D} (leg : c.Leg t t x x) :
    ∃ y, c.Leg s s y y ∧ c.Leg t s x y
  shift {t} {x y : d.Vessel D} (xt : c.Leg t t x x) (yt : c.Leg t t y y) :
    ∃ g : d.Gauge, y = x.shift g

variable {c time} {t s : ℝ} {x y : d.Vessel D}

theorem pass_cyl (x : d.Vessel D) :
    pass (x.push (D.sub.sys.rankCyl d.spindle)) = (sail x).push d.L₁ :=
  (Meter.ext fun _ _ => D.sub.incl.app_cyl ..).trans (d.push1 (sail x))

theorem pass_lcyl (x : d.Vessel D) :
    pass (x.push (D.sub.sys.rankLCyl d.spindle)) = (sail x).push d.L₂ :=
  (Meter.ext fun _ _ => D.sub.incl.app_lcyl ..).trans (d.push2 (sail x))

section Lift
variable [D.sub.sys.Complete]

theorem leg_iff {a : d.Lifted D} (passes : pass a = c.move t s) :
    c.Leg t s x y ↔
      a.HasMul (x.push (D.sub.sys.rankCyl d.spindle)) (y.push (D.sub.sys.rankLCyl d.spindle)) := by
  have := RankMetric.rankCC_of_completeSpace (D.sub.sys.pred d.double)
  unfold Leg Thread
  rw [← pass_cyl, ← pass_lcyl, ← passes]
  exact ⟨fun h => h.of_push (by simp), fun h => h.push _⟩

end Lift

theorem lift_move [d.Stable] (drive : d.Drives D time) (ts : d.Short t s) :
    ∃ a : d.Lifted D, pass a = c.move t s :=
  Meter.exists_push (f := D.sub.incl.rankHom d.double) (by simp) fun E _ =>
    ⟨⟨_, (drive.move c ts E).1⟩, rfl⟩

theorem Leg.turn [d.Stable] [D.sub.sys.Complete] (drive : d.Drives D time)
    (ts : d.Short t s) (h : c.Leg t s x y) (z : Z) :
    c.Leg (t + time z) (s + time z) (steer z x) (steer z y) := by
  obtain ⟨a,ha⟩ := lift_move (c := c) drive ts
  let f := D.action.act z
  let g := f.rankHom d.double
  let b := a.push g
  have hb : pass b = c.move (t + time z) (s + time z) := Meter.ext fun E _ => by
    rw [← (drive.move c ts E).2 z, ← ha]
    exact (D.eval_incl z (a.cell E)).symm
  have hx : (x.push (D.sub.sys.rankCyl d.spindle)).push g =
      (steer z x).push (D.sub.sys.rankCyl d.spindle) :=
    Meter.ext fun _ _ => f.app_cyl ..
  have hy : (y.push (D.sub.sys.rankLCyl d.spindle)).push g =
      (steer z y).push (D.sub.sys.rankLCyl d.spindle) :=
    Meter.ext fun _ _ => f.app_lcyl ..
  rw [leg_iff hb, ← hx, ← hy]
  exact ((leg_iff ha).mp h).push g

/-! ### Reverse convention for P2: the edge points from wire 2 to wire 1. -/

def Edge (c : d.Chart) (t s : ℝ) (a : d.Lifted D) : Prop := pass a⁻¹ = c.move t s

theorem edge [d.Stable] (drive : d.Drives D time) (ts : d.Short t s) :
    ∃ a : d.Lifted D, c.Edge t s a := by
  obtain ⟨a,ha⟩ := lift_move (c := c) drive ts
  exact ⟨a⁻¹, by unfold Edge; rw [inv_inv]; exact ha⟩

section

variable [D.sub.sys.Complete]

theorem leg_edge {a : d.Lifted D} (h : c.Edge t s a) :
    c.Leg t s x y ↔
      (x.push (D.sub.sys.rankCyl d.spindle)).HasMul
      (y.push (D.sub.sys.rankLCyl d.spindle))⁻¹ a := by
  rw [leg_iff h]
  constructor
  · intro k
    simpa only [inv_inv] using k.inv_left.inv_right
  · intro k
    simpa only [inv_inv] using k.inv_right.inv_left

theorem Edge.triangle {r} {a b f : d.Lifted D}
    (ha : c.Edge t s a) (hb : c.Edge s r b) (hf : c.Edge t r f)
    (ts : d.Short t s) (sr : d.Short s r) (tr : d.Short t r) :
    (a.push (D.sub.sys.rankCyl12 d.spindle)).HasMul
      (b.push (D.sub.sys.rankLCyl d.spindle))
      (f.push (D.sub.sys.rankCyl13 d.spindle)) := by
  let F := D.sub.incl.rankHom d.tripleWire
  have := RankMetric.rankCC_of_completeSpace (D.sub.sys.pred d.tripleWire)
  suffices
      (b⁻¹.push (D.sub.sys.rankLCyl d.spindle)).HasMul
        (a⁻¹.push (D.sub.sys.rankCyl12 d.spindle))
        (f⁻¹.push (D.sub.sys.rankCyl13 d.spindle)) by
    simpa only [Meter.push_inv, inv_inv] using this.inv
  apply Meter.HasMul.of_push (f := F) _ (by simp [F])
  have H := c.triangle ts tr sr
  unfold Edge at ha hb hf
  rw [← ha,← hb,← hf,← d.push12,← d.push23,← d.push13] at H
  have e1 : (a⁻¹.push (D.sub.sys.rankCyl12 d.spindle)).push F = (pass a⁻¹).push d.p12 :=
    Meter.ext fun _ _ => rfl
  have e2 : (b⁻¹.push (D.sub.sys.rankLCyl d.spindle)).push F = (pass b⁻¹).push d.p23 :=
    Meter.ext fun _ _ => rfl
  have e3 : (f⁻¹.push (D.sub.sys.rankCyl13 d.spindle)).push F = (pass f⁻¹).push d.p13 :=
    Meter.ext fun _ _ => rfl
  rw [e1,e2,e3]
  exact H

end

theorem Rudder.voyage (r : c.Rudder D) :
    ∃ (f : c.Frames) (v : ℝ → d.Vessel D), (∀ t, sail (v t) = f.frame t) ∧
      ∀ {t s}, d.Short t s → c.Leg t s (v t) (v s) := by
  obtain ⟨f,h⟩ := frames (c := c) (fun a => ∃ x : d.Vessel D, sail x = a)
    (by obtain ⟨x,h⟩ := r.init; exact ⟨_,⟨x,rfl⟩,h⟩)
    (by
      rintro t s _ ts ⟨x,rfl⟩ h
      obtain ⟨y,hy,b⟩ := r.hop ts h
      exact ⟨_,⟨y,rfl⟩,hy,b⟩)
  choose v hv using h
  exact ⟨f, v, hv, fun ts => by unfold Leg; rw [hv,hv]; exact f.thread ts⟩

variable [d.Stable] [D.sub.sys.Complete] [TopologicalSpace Z] [IsTopologicalGroup Z]

theorem Rudder.faces [EvalRank]
    (r : c.Rudder D) (drive : d.Drives D time)
    (cont : D.action.IsContinuous)
    (ontime : Continuous time) (mul : ∀ z w, time (z*w) = time z + time w) :
    d.Faces D time := by
  obtain ⟨f,v,hv,leg⟩ := r.voyage
  have mem (t E) : d.seedMem D ((f.frame t).cell E) := by
    rw [← hv]
    exact D.sub.incl_mem _

  have ev (z t E) :
      d.seedEval D z ((f.frame t).cell E) = (sail (steer z (v t))).cell E := by
    rw [← hv]
    exact D.eval_incl z ((v t).cell E)
  obtain ⟨γ,gcont,gact⟩ := f.flight (d.seedEval D) time ontime mul
    (fun _ _ => D.eval_one (mem _ _)) (fun _ _ z w => D.eval_mul z w _)
    (by
      intro t E
      simp_rw [ev]
      exact (D.sub.incl.rankHom d.spindle).continuous.comp (cont ((v t).cell E)))
    (by
      intro z
      obtain ⟨g,hg⟩ := r.shift (leg (d.short _))
        ((leg (d.short 0)).turn drive (d.short 0) z)
      refine ⟨fun t => sail (steer z (v t)), g, ev z, fun _ _ ts => (leg ts).turn drive ts z, ?_⟩
      dsimp only
      rw [hg, ← hv]
      exact Meter.push_shift ..)
  obtain ⟨o,origin⟩ := f.anchored
  refine ⟨d.gaugeRep.comp γ,o,fun _ => (d.gaugeRep_continuous _).comp gcont,
    fun _ _ => d.gaugeRep_maps _ (mem_range_self _), ?_⟩
  intro p hp e z check j hj S hs hb
  have h := f.observe origin hp j hj (a := γ z)
    (fun E => (gact z E) ▸ drive.meets (mem 0 E) check) hs hb
  change ⟪d.c.u o, d.c.u _⟫_ℂ ∈ S at h
  rw [d.turn_u] at h
  exact h

end Chart

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage
