module

public import OAI.NumberTheory.Langlands.LatticeModifications.Worksheet.Positive
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The changing pair of offers for one insertion chamber

Variant of `force:tents` (Paper 4). Three favorable heights on reserved
rows: the unpaid part of the meter target (`apex`) and two local discounts
(`shallow`, `deep`). Construct an ordered pair of heights (lower
and upper). Their change is confined to the discounted sites; moreover,
even where the height difference is very small, the upper height is
still appreciably discounted relative to the apex. Thus to measure an
offer change, we only need the meter price to a fixed finite tolerance.

Numerical lemmas only; no pressure here.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Insertion

structure Tip (V : Type*) where
  apex : V
  shallow : V
  deep : V

/-- Size of raise on the source rows. (`κ` safety scale, `δ` small dimensionless.) -/
def raise (δ κ : ℝ) : ℝ := δ * κ + δ^2 * (2 * κ)

namespace Tip

variable {V V' : Type*} {δ κ : ℝ}

/-- Apply a function vertexwise. -/
def map (f : V → V') (T : Tip V) : Tip V' :=
  ⟨f T.apex, f T.shallow, f T.deep⟩

/-- All three vertices agree. -/
def Flat (T : Tip V) : Prop :=
  T.apex = T.shallow ∧ T.apex = T.deep

section

variable [AddCommGroup V] [Module ℝ V]


/-- Height to gain *from*. -/
def lower (T : Tip V) (δ : ℝ) : V :=
  (1 - δ - δ^2) • T.apex + δ^2 • T.deep + δ • T.shallow

/-- Height to gain *to*. -/
def upper (T : Tip V) (δ : ℝ) : V :=
  (1 - δ - δ^2) • T.apex + δ^2 • T.deep + δ • T.apex

lemma difference (T : Tip V) (δ : ℝ) :
    T.upper δ - T.lower δ = δ • (T.apex - T.shallow) := by
  rw [upper, lower, add_sub_add_left_eq_sub, smul_sub]

lemma upper_discount (T : Tip V) (δ : ℝ) :
    T.apex - T.upper δ = δ^2 • (T.apex - T.deep) := by
  unfold upper
  module

variable [AddCommGroup V'] [Module ℝ V'] (f : V →ₗ[ℝ] V')

lemma lower_map (T : Tip V) (δ : ℝ) :
    (T.map f).lower δ = f (T.lower δ) := by
  simp [lower, map]

lemma upper_map (T : Tip V) (δ : ℝ) :
    (T.map f).upper δ = f (T.upper δ) := by
  simp [upper, map]

lemma Flat.value {T : Tip V} (h : T.Flat) (δ : ℝ) :
    T.lower δ = T.apex ∧ T.upper δ = T.apex := by
  have e := T.difference δ
  have e' := T.upper_discount δ
  rw [← h.1, sub_self, smul_zero, sub_eq_zero] at e
  rw [← h.2, sub_self, smul_zero, sub_eq_zero] at e'
  exact ⟨(e'.trans e).symm, e'.symm⟩

end

/-- Safety discounts at one site. -/
structure Good (T : Tip ℝ) (κ : ℝ) : Prop where
  shallow_le : T.shallow ≤ T.apex
  shallow_high : T.apex - T.shallow ≤ κ
  deep_le : T.deep ≤ T.apex
  deep_high : T.apex - T.deep ≤ 2 * κ
  safety : T.shallow < T.apex → κ ≤ T.apex - T.deep

variable {T : Tip ℝ}

lemma Good.le (h : T.Good κ) (hδ : 0 ≤ δ) : T.lower δ ≤ T.upper δ := by
  rw [← sub_nonneg, T.difference, smul_eq_mul]
  exact mul_nonneg hδ (sub_nonneg.mpr h.shallow_le)

/-- Old source offer containment after projection. -/
lemma Good.discount (h : T.Good κ) (hδ : 0 ≤ δ) :
    T.apex - T.lower δ ≤ raise δ κ := by
  rw [← sub_add_sub_cancel T.apex (T.upper δ), T.upper_discount, T.difference, add_comm]
  exact add_le_add (mul_le_mul_of_nonneg_left h.shallow_high hδ)
    (mul_le_mul_of_nonneg_left h.deep_high (sq_nonneg _))

/-- New source offer delivers at this safety margin over the apex fee. -/
lemma Good.secure (h : T.Good κ) (hδ : 0 ≤ δ) (hne : T.lower δ < T.upper δ) :
    δ^2 * κ ≤ T.apex - T.upper δ := by
  rw [← sub_pos, T.difference, smul_eq_mul] at hne
  have hne' := sub_pos.mp (pos_of_mul_pos_right hne hδ)
  rw [T.upper_discount, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (h.safety hne') (sq_nonneg _)

/-- Canonical tip discounted by the competing branch `a`. -/
def competing (r a κ : ℝ) : Tip ℝ :=
  ⟨r, min r (a - κ), min r (a - 2*κ)⟩

lemma good_competing {r a : ℝ} (ha : r ≤ a) (hk : 0 ≤ κ) :
    (competing r a κ).Good κ := by
  refine ⟨min_le_left .., ?_, min_le_left .., ?_, ?_⟩
  · exact sub_le_comm.mp (le_min (sub_le_self _ hk) (sub_le_sub_right ha _))
  · exact sub_le_comm.mp (le_min (sub_le_self _ (by positivity)) (sub_le_sub_right ha _))
  · change min _ _ < r → κ ≤ r - min r (a - 2*κ)
    rw [min_lt_iff]
    intro h
    refine le_trans ?_ (sub_le_sub_left (min_le_right ..) r)
    linarith only [h.resolve_left (lt_irrefl _)]

lemma flat_competing {r a : ℝ} (h : r ≤ a - 2*κ) (hk : 0 ≤ κ) :
    (competing r a κ).Flat :=
  ⟨(min_eq_left (show r ≤ a - κ by linarith)).symm, (min_eq_left h).symm⟩


/-- The two tip prices gain energy at least the discounted apex charge on
the designated rows. The cone hypothesis suffices with any rational
geometry as long as its degree inequalities have been extended multilinearly. -/
lemma gain {V : Type*} [AddCommGroup V] [Module ℝ V] {Row : Type*} [Fintype Row]
    {W : Worksheet V Row} {C : Set V}
    (add : ∀ {a b}, a ∈ C → b ∈ C → a+b ∈ C)
    (smul : ∀ {t : ℝ} {a}, 0 ≤ t → a ∈ C → t • a ∈ C)
    (pos : W.Positive C) (T : Tip V)
    (hr : T.apex ∈ C) (hs : T.shallow ∈ C) (ht : T.deep ∈ C)
    (nonneg : ∀ i, 0 ≤ W.eval i (T.apex - T.shallow))
    (s : Finset Row) (hits : ∀ i ∈ s, κ ≤ W.eval i (T.apex - T.shallow))
    (hδ : 0 ≤ δ) (hp : 0 ≤ 1 - δ - δ^2) :
    δ * κ * (1 - δ - δ^2)^W.d * ∑ i ∈ s, W.charge T.apex i ≤
    W.energy (T.lower δ) (T.upper δ) := by
  apply pos.energy_lower hr hp
  · exact add (add (smul hp hr) (smul (sq_nonneg _) ht)) (smul hδ hs)
  · exact add (add (smul hp hr) (smul (sq_nonneg _) ht)) (smul hδ hr)
  · rw [lower, add_assoc, add_sub_cancel_left]
    exact add (smul (sq_nonneg _) ht) (smul hδ hs)
  · rw [upper, add_assoc, add_sub_cancel_left]
    exact add (smul (sq_nonneg _) ht) (smul hδ hr)
  · intro i
    rw [T.difference, map_smul, smul_eq_mul]
    exact mul_nonneg hδ (nonneg i)
  · intro i hi
    rw [T.difference, map_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hits i hi) hδ

end Tip

end OAI.NumberTheory.Langlands.LatticeModifications.Insertion
