module

public import OAI.NumberTheory.Langlands.LMS.Family
public import OAI.NumberTheory.Langlands.LMS.JAPI
import OAI.Geometry.Langlands.BTDilations
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.NumberTheory.Langlands.LMS.Solar.SolarOrder

/-!
# Pull an isometric correspondence back along specialization rays

No completeness of the matching or the specialized images required.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LMS.Solar

open Geometry.Langlands

open _root_.Filter Topology

universe u

variable {C : Ac.{u}} [Tensor C] [Rows C]
  {G H S T : LMS C} [G.Cone] [H.Cone]
  (a : G.Solar S) (b : H.Solar T)

/-- Relation on source points given by the target relation at all ray times. -/
def rayRel (R : S.Rel T) : G.Rel H where
  has x y := ∀ t, 0 ≤ t → R.has (a (dilate t x)) (b (dilate t y))
  zero A t _ := by simpa using R.zero A
  act h e t ht := by
    rw [← G.act_dilate, ← H.act_dilate, a.map_act, b.map_act]
    exact R.act (h _ ht) e
  shift h r t ht := by
    rw [dilate_shift _ ht, dilate_shift _ ht, a.map_shift, b.map_shift]
    exact R.shift (h _ ht) _
  sum h h' s t ht := by
    rw [← G.sum_dilate, ← H.sum_dilate, a.map_sum, b.map_sum]
    exact R.sum (h _ ht) (h' _ ht) s
  mul h h' t ht := by
    rw [← G.mul_dilate, ← H.mul_dilate, a.map_mul, b.map_mul]
    exact R.mul (h _ ht) (h' _ ht)

variable {R : S.Rel T}

theorem rayRel_isometric (h : R.Isometric)
    (ha : ∀ {A} (x y : G A), Tendsto
      (fun t => dist (a (dilate t x)) (a (dilate t y)) / t) atTop (𝓝 (dist x y)))
    (hb : ∀ {A} (x y : H A), Tendsto
      (fun t => dist (b (dilate t x)) (b (dilate t y)) / t) atTop (𝓝 (dist x y))) :
    (rayRel a b R).Isometric := by
  intro A x y x' y' hx hy
  exact tendsto_nhds_unique (ha ..) ((hb ..).congr'
    ((eventually_ge_atTop 0).mono fun t ht =>
      congrArg (· / t) (h (hx t ht) (hy t ht)).symm))

theorem rayRel_J [JTheory.{u}] (h : R.Isometric) {A} {x : G A} {y} (hx : (rayRel a b R).has x y)
    {u : S A} {v} (hu : R.has u v) :
    a.J x u = b.J y v := by
  have hn := h (hx 1 zero_le_one) (R.zero A)
  rw [one_dilate, one_dilate, a.dist_zero, b.dist_zero] at hn
  refine tendsto_nhds_unique (a.laws.J_seq x u) ((b.laws.J_seq y v).congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [h (hx t ht) hu, hn]
