module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Geometry
import Mathlib.Tactic.FieldSimp

/-!
# Strict triangle guards

A common notation for the conditions in Lemmas
`fc:gates:lower` (`Guard A F B`) and `fc:gates:upper`
(`Guard A.flip B H`). Also useful for the splitting
construction.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pattern

open TimeGroup

variable {K : Type*} [Group K] [TopologicalSpace K]
local notation "Z" => TimeGroup K
variable {a b c a' b' c' : Pattern (TimeGroup K)}

/-- Strict triangle inequality. -/
def Guard (a b c : Pattern Z) : Prop :=
  ∀ x ∈ a.carrier, ∀ y ∈ b.carrier,
    a x + b y / scale x < c (x * y)

theorem Guard.mono (h : Guard a b c) (ha : a' ≤ a) (hb : b' ≤ b) (hc : c ≤ c') :
    Guard a' b' c' :=
  fun x hx y hy => (add_le_add (ha.2 x)
    (div_le_div_of_nonneg_right (hb.2 y) (scale_pos x).le)).trans_lt
      ((h _ (ha.1 hx) _ (hb.1 hy)).trans_le (hc.2 _))

theorem Guard.left (h : Guard a b c) {x y} (hx : x ∈ a.carrier) (hy : y ∈ b.carrier) :
    a x < c (x * y) :=
  (le_add_of_nonneg_right (div_nonneg (b.nonneg y) (scale_pos x).le)).trans_lt
    (h x hx y hy)

theorem Guard.pos (h : Guard a b c) {x y} (hx : x ∈ a.carrier) (hy : y ∈ b.carrier) :
    0 < c (x * y) :=
  (a.nonneg x).trans_lt (h.left hx hy)

theorem Guard.triangle (h : Guard a b c) : Triangle a b c :=
  fun x hx y hy => ⟨mem_carrier (h.pos hx hy), (h x hx y hy).le⟩

theorem Triangle.guard (h : Triangle a b c) (m : c.Margin c') : Guard a b c' := by
  intro x hx y hy
  obtain ⟨hc, k⟩ := h x hx y hy
  exact k.trans_lt (m _ hc)

theorem Margin.guard_left [T2Space K] (h : a.Margin b) : Guard (single 1 0) a b :=
  (triangle_left a).guard h

theorem Margin.guard_right [T2Space K] (h : a.Margin b) : Guard a (single 1 0) b :=
  (triangle_right a).guard h

variable [IsTopologicalGroup K]

theorem Guard.upper (h : Guard a.flip b c) {x y}
    (hx : x ∈ a.carrier) (hy : y ∈ b.carrier) :
    scale x * (a x + b y) < c (x⁻¹ * y) := by
  simpa [mul_add, mul_comm (b y)] using h x⁻¹ (by simpa) y hy

theorem Guard.disjoint (h : Guard a.flip b c) (hc : c 1 = 0) :
    Disjoint a.carrier b.carrier := by
  rw [Set.disjoint_left]
  intro x hx hy
  have hh := h.pos (x := x⁻¹) (by simpa) hy
  simp [hc] at hh

theorem Guard.shift (h : Guard a b c) (x y z) :
    Guard (a.shift x y) (b.shift y z) (c.shift x z) := by
  intro u hu v hv
  rw [shift_apply, shift_apply, shift_apply]
  have e (r : ℝ) : scale y * r / scale u = scale x * (r / scale (x * u / y)) := by
    rw [scale_div, scale_mul]
    have hx := scale_pos x
    have hy := scale_pos y
    have hu := scale_pos u
    field_simp
  rw [e, ← mul_add, show x * (u * v) / z = x * u / y * (y * v / z) by
    simp [div_eq_mul_inv, mul_assoc]]
  exact mul_lt_mul_of_pos_left (h _ hu _ hv) (scale_pos _)

@[simp]
theorem flip_id [T2Space K] : flip (single (1 : Z) 0) = single 1 0 := by
  rw [single_zero]
  exact ext' (by ext; simp) (by simp)

theorem flip_mono (h : a ≤ b) : a.flip ≤ b.flip := twist_mono _ h

theorem shift_mono (h : a ≤ b) (x y) : a.shift x y ≤ b.shift x y := twist_mono _ h

end OAI.NumberTheory.Langlands.FundamentalCurve.Pattern
