module

public import OAI.NumberTheory.Langlands.EN.Em.ClosedEm
public import OAI.NumberTheory.Langlands.ReadLocal
public import OAI.NumberTheory.Langlands.WireLens
import OAI.NumberTheory.Langlands.ConeContraction
import OAI.NumberTheory.Langlands.EN.EmitterPull
import OAI.NumberTheory.Langlands.BTMetric
import OAI.NumberTheory.Langlands.EntropyGeoMetric

/-!
# Completed emitters as states

A chart (`Em.Chart`) codes bounded emitters densely as coordinates,
and all coordinates decode by isometry into the ambient state space.

This file treats local coordinates (rooms).
See also `Arrows.Scene.Indicators.GenState` for generic coordinates (scores).
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.EN.Em

variable {K : LabelKit} {G : Geo K} {A B : ALab K}

variable {X : Type} [MetricSpace X]

/-- Extend a chart by isometry. -/
def decode (e : Em G A → X) : X → State G A.lab :=
  Classical.epsilon fun d => Isometry d ∧ ∀ x : Em G A, d (e x) = x.state

variable [Lattice X] [Zero X]

/-- Chart predicate. -/
structure Chart [EmCore G] (e : Em G A → X) (d : X → State G A.lab) : Prop where
  isometry : Isometry d
  decode_apply (x) : d (e x) = x.state
  dense : DenseRange e
  map_zero : e 0 = 0
  map_sup (x y) : e (x ⊔ y) = e x ⊔ e y
  map_inf (x y) : e (x ⊓ y) = e x ⊓ e y

variable {e : Em G A → X} {d : X → State G A.lab}

namespace Chart

section
variable [EmCore G] (h : Chart e d)

theorem of_isometry (he : Isometry e) (hd : DenseRange e) (hz : e 0 = 0)
    (hs : ∀ x y, e (x ⊔ y) = e x ⊔ e y) (hi : ∀ x y, e (x ⊓ y) = e x ⊓ e y) :
    Chart e (decode e) :=
  let k := Classical.epsilon_spec
    (isometry_of_families state hd (fun x y => (he.dist_eq x y).symm))
  ⟨k.1, k.2, hd, hz, hs, hi⟩

include h

theorem continuous : Continuous d := h.isometry.continuous

theorem dist (u v : X) : dist (d u) (d v) = dist u v := h.isometry.dist_eq u v

theorem zero : d 0 = 0 := by
  rw [← h.map_zero, h.decode_apply, state_zero]

theorem pairing (u v : X) : pairing (d u) (d v) = pairing u v :=
  h.isometry.pairing h.zero _ _

theorem interp [CAT0 X] (u v : X) (t : ℝ) :
    d (interp u v t) = interp (d u) (d v) t :=
  h.isometry.interp ..

theorem dilate [CAT0Cone X] [IsCone G] (u : X) (t : ℝ) :
    d (dilate t u) = dilate t (d u) :=
  h.isometry.dilate h.zero ..

theorem coneAdd [CAT0Cone X] [IsCone G] (u v : X) :
    d (coneAdd u v) = coneAdd (d u) (d v) :=
  h.isometry.coneAdd h.zero ..

theorem mem (u : X) : d u ∈ closedEm G A := by
  refine h.dense.induction_on u (isClosed_closure.preimage h.continuous) ?_
  intro x
  rw [h.decode_apply]
  exact x.mem_closedEm

theorem range [CompleteSpace X] : Set.range d = closedEm G A := by
  refine Set.Subset.antisymm (Set.range_subset_iff.mpr h.mem)
    (closure_minimal ?_ h.isometry.isClosedEmbedding.isClosed_range)
  exact Set.range_subset_iff.mpr (fun x => ⟨_, h.decode_apply x⟩)

theorem warm (f : X → X) (hc : Continuous f) (t : ℝ)
    (hf : ∀ x, f (e x) = e (shift x t)) (u : X) :
    d (f u) = warm (d u) t := by
  refine h.dense.induction_on u
    (isClosed_eq (h.continuous.comp hc) (h.continuous.warm continuous_const)) ?_
  intro x
  rw [hf, h.decode_apply, h.decode_apply, state_shift]

end

variable [EmErrorTheorem] [Control G] [Split G] {N : ALab.Nulls K}

theorem gate (h : Chart e d) (hr : RatesOK G N) (g : ALab.ApproxGate N A B) :
    Chart (fun x => e (x.act hr g.symm)) (fun u => push g.gate (d u)) where
  isometry := (isometry_push g.gate).comp h.isometry
  decode_apply x := by
    rw [h.decode_apply, ← state_act hr g, act_act_inv]
  dense := h.dense.mono (by rintro _ ⟨x, rfl⟩; exact ⟨x.act hr g, congrArg e (act_inv_act ..)⟩)
  map_zero := by rw [act_zero, h.map_zero]
  map_sup x y := by rw [act_sup, h.map_sup]
  map_inf x y := by rw [act_inf, h.map_inf]

end Chart
end OAI.NumberTheory.Langlands.EN.Em

namespace OAI.NumberTheory.Langlands.Arrows.Scene.Windows

open Langlands.EN

variable {K : LabelKit} {G : Geo K} [EmSceneTheorem] [Control G] [Split G]
variable {P : ALab.Plan K} {hr : RatesOK G P.N} (W : (emScene G P hr).Windows)
variable {X : P.rows.Obj} {r : ℝ} (Q : Win.Room (W.clock X) r)

/-- Local coordinate decoded as a state. -/
def localState : Q → State G (P.label X).lab := Em.decode (W.readLocal Q)

theorem chart : Em.Chart (W.readLocal Q) (W.localState Q) :=
  .of_isometry (W.isometry_readLocal Q) (W.denseRange_readLocal Q) (W.readLocal_zero Q)
    (W.readLocal_sup Q) (W.readLocal_inf Q)

theorem localState_readLocal (x : Em G (P.label X)) :
    W.localState Q (W.readLocal Q x) = x.state :=
  (W.chart Q).decode_apply x

theorem localState_shift (u : Q) (t : ℝ) :
    W.localState Q (BT.shift u t) = warm (W.localState Q u) t :=
  (W.chart Q).warm _ (BTMetric.isometry_shift t).continuous t
    (fun _ => (W.readLocal_shift Q _ _).symm) u

theorem localState_lift {a b} (u : Sb (W.win X a b)) :
    W.localState Q (Q.lift u) = Em.state ((W.lens a b).read (X := X) u) := by
  rw [← W.readLocal_read, W.localState_readLocal]

theorem lon_localState (u : Q) : lon (W.localState Q u) = rk u := by
  refine (W.denseRange_readLocal Q).induction_on u
    (isClosed_eq (W.chart Q).continuous.lon BTMetric.continuous_rk) ?_
  intro x
  rw [rk_readLocal, localState_readLocal]
  rfl

variable {A : ALab K} (w : P.Wire A) (Q : Win.Room (W.clock w.row) r)

def readLocalWire (x : Em G A) : Q :=
  W.readLocal Q (x.act hr w.approxGate.symm)

def localStateWire (u : Q) : State G A.lab :=
  push w.gate (W.localState Q u)

theorem chartWire : Em.Chart (W.readLocalWire w Q) (W.localStateWire w Q) :=
  (W.chart Q).gate hr w.approxGate

theorem localStateWire_lift {a b} (u : Sb (W.win w.row a b)) :
    W.localStateWire w Q (Q.lift u) = ((W.lens a b).readWire w u).state := by
  rw [localStateWire, localState_lift]; rfl

theorem readLocalWire_readWire {a b} (u : Sb (W.win w.row a b)) :
    W.readLocalWire w Q ((W.lens a b).readWire w u) = Q.lift u := by
  rw [readLocalWire, Lens.readWire, Em.act_inv_act, readLocal_read]

end OAI.NumberTheory.Langlands.Arrows.Scene.Windows
