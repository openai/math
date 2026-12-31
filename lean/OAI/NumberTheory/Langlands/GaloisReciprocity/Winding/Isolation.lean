module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-!
# An isolation bound on a product

Abstract inequality for the winding argument. Suppose `F` on tuples
is submodular for a set of coordinate changes from `x` to `y`. Then
its change is bounded above by adding changes at each single coordinate.

If `x` is scalar and each isolated change has a bound given by a scalar
average, one can bound `F y` by the **common-draw** average plus an
isolation remainder calculated entirely on scalars. If the latter
cost function is quadratic, the remainder is translation invariant:
the same up or down, and only depends on difference.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open MeasureTheory

variable {ι : Type*}

section
variable {X : Type*}

open Classical in
/-- Change from `x` to `y` on a set of coordinates. -/
def swapIn (x y : ι → X) (s : Finset ι) (i : ι) : X := if i ∈ s then y i else x i

lemma swapIn_apply [DecidableEq ι] (x y : ι → X) (s : Finset ι) (i : ι) :
    swapIn x y s i = if i ∈ s then y i else x i := by simp [swapIn]

lemma swapIn_mem (x y : ι → X) {s : Finset ι} {i} (h : i ∈ s) : swapIn x y s i = y i := ite_eq_left h

lemma swapIn_notMem (x y : ι → X) {s : Finset ι} {i} (h : i ∉ s) :
    swapIn x y s i = x i := ite_eq_right h

@[simp] lemma swapIn_empty (x y : ι → X) : swapIn x y ∅ = x := by funext; simp [swapIn]

@[simp] lemma swapIn_univ [Fintype ι] (x y : ι → X) : swapIn x y Finset.univ = y := by
  funext; simp [swapIn]

lemma swapIn_pred {P : ι → X → Prop} {x y : ι → X} (s : Finset ι)
    (hx : ∀ i, P i (x i)) (hy : ∀ i, P i (y i)) (i) : P i (swapIn x y s i) := by
  unfold swapIn
  split
  · exact hy i
  · exact hx i

/-- Remainder of summing isolated changes, compared to total change. -/
def remainder [Fintype ι] (F : (ι → X) → ℝ) (x y : ι → X) : ℝ :=
  ∑ i, (F (swapIn x y {i}) - F x) - (F y - F x)

/-- DR for disjoint changes from x to y. -/
def CheapChanges (F : (ι → X) → ℝ) (x y : ι → X) : Prop :=
  ∀ s t u : Finset ι, Disjoint s t → (∀ i, i ∈ u ↔ i ∈ s ∨ i ∈ t) →
    F (swapIn x y u) + F x ≤ F (swapIn x y s) + F (swapIn x y t)

section

variable [Fintype ι] {F : (ι → X) → ℝ} {x y : ι → X}

lemma CheapChanges.le (h : CheapChanges F x y) :
    F y - F x ≤ ∑ i, (F (swapIn x y {i}) - F x) := by
  classical
  suffices ∀ s, F (swapIn x y s) - F x ≤ ∑ i ∈ s, (F (swapIn x y {i}) - F x) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    linarith only [ih, h {i} s (insert i s) (by simpa using hi) (by simp)]

variable {Y Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (f : (ι → Y) → ℝ) (a : ι → Y) (b : Ω → ι → Y)

lemma CheapChanges.isolate (h : CheapChanges F x y)
    (he : F x = f a)
    (hi : ∀ i, Integrable (fun t => f (swapIn a (b t) {i})) μ)
    (hle : ∀ i, F (swapIn x y {i}) ≤ ∫ t, f (swapIn a (b t) {i}) ∂μ)
    (C : Ω → ℝ) (hC : Integrable C μ)
    (hc : ∀ᵐ t ∂μ, f (b t) + remainder f a (b t) ≤ C t) :
    F y ≤ ∫ t, C t ∂μ := by
  have hi' (i) : Integrable (fun t => f (swapIn a (b t) {i}) - f a) μ :=
    (hi i).sub (integrable_const _)
  rw [← sub_le_sub_iff_right (F x)]
  calc
    _ ≤ ∑ i, (F (swapIn x y {i}) - F x) := h.le
    _ ≤ ∑ i, ∫ t, f (swapIn a (b t) {i}) - f a ∂μ := Finset.sum_le_sum fun i _ => by
      rw [integral_sub (hi i) (integrable_const _), integral_const, probReal_univ, one_smul, he]
      exact sub_le_sub_right (hle i) _
    _ = ∫ t, ∑ i, (f (swapIn a (b t) {i}) - f a) ∂μ := (integral_finsetSum _ (fun i _ => hi' i)).symm
    _ ≤ ∫ t, C t - f a ∂μ := by
      apply integral_mono_ae (integrable_finsetSum _ fun i _ => hi' i) (hC.sub (integrable_const _))
      filter_upwards [hc] with t ht
      rw [Pi.sub_apply]
      unfold remainder at ht
      linarith only [ht]
    _ = _ := by rw [integral_sub hC (integrable_const _), integral_const, probReal_univ, one_smul, he]

end

lemma remainder_eq [Fintype ι] [DecidableEq ι] (f : (ι → X) → ℝ) {x y z t : ι → X}
    (h : ∀ s i, i ∉ s →
      f (swapIn x y s) + f (swapIn x y {i}) - f (swapIn x y (insert i s)) - f x =
        f (swapIn z t s) + f (swapIn z t {i}) - f (swapIn z t (insert i s)) - f z) :
    remainder f x y = remainder f z t := by
  let r (a b : ι → X) (s : Finset ι) :=
    ∑ i ∈ s, (f (swapIn a b {i}) - f a) - (f (swapIn a b s) - f a)
  suffices ∀ s, r x y s = r z t s by
    simpa only [r, swapIn_univ, remainder] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [r]
  | insert i s hi ih =>
    unfold r at ih ⊢
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    linarith only [ih, h s i hi]

end

/-- Quadraticity rule in the box [0,c]. -/
structure CubeCost (f : (ι → ℝ) → ℝ) (c : ι → ℝ) : Prop where
  zero : f 0 = 0
  cube {x y z : ι → ℝ} : 0 ≤ x → 0 ≤ y → 0 ≤ z → x + y + z ≤ c →
    f (x + y) + f (x + z) - f (x + y + z) - f x =
      f y + f z - f (y + z)

namespace CubeCost

variable {f : (ι → ℝ) → ℝ} {x d c : ι → ℝ}

lemma remainder_zero [Fintype ι] (hf : CubeCost f c) (d) :
    remainder f 0 d = ∑ i, f (swapIn 0 d {i}) - f d := by simp [remainder, hf.zero]

private lemma delta_add [DecidableEq ι] (d : ι → ℝ) {s : Finset ι} {i} (hi : i ∉ s) :
    swapIn 0 d s + swapIn 0 d {i} = swapIn 0 d (insert i s) := by
  funext j
  by_cases hj : j = i
  · subst j; simp [swapIn, hi]
  · simp [swapIn, hj]

private lemma delta_nonneg (hd : 0 ≤ d) (s) : 0 ≤ swapIn 0 d s :=
  swapIn_pred (P := fun _ r => 0 ≤ r) s (fun _ => le_rfl) hd

lemma remainder_up [Fintype ι] (hf : CubeCost f c)
    (hx : 0 ≤ x) (hd : 0 ≤ d) (hc : x + d ≤ c) :
    remainder f x (x + d) = remainder f 0 d := by
  classical
  have he (s) : swapIn x (x + d) s = x + swapIn 0 d s := by
    funext j
    by_cases hj : j ∈ s <;> simp [swapIn, hj]
  apply remainder_eq
  intro s i hi
  rw [he, he, he, hf.zero, sub_zero, ← delta_add d hi, ← add_assoc]
  apply hf.cube hx (delta_nonneg hd _) (delta_nonneg hd _)
  rw [add_assoc, delta_add d hi]
  exact (add_le_add le_rfl
    (swapIn_pred (P := fun j r => r ≤ d j) _ hd (fun _ => le_rfl))).trans hc

lemma remainder_down [Fintype ι] (hf : CubeCost f c)
    (hx : 0 ≤ x) (hd : 0 ≤ d) (hc : x + d ≤ c) :
    remainder f (x + d) x = remainder f 0 d := by
  classical
  have he (s) : swapIn (x + d) x s + swapIn 0 d s = x + d := by
    funext j
    by_cases hj : j ∈ s <;> simp [swapIn, hj]
  apply remainder_eq
  intro s i hi
  set z := swapIn (x + d) x (insert i s)
  have e : z + swapIn 0 d s + swapIn 0 d {i} = x + d := by
    rw [add_assoc, delta_add d hi, he]
  have ei : z + swapIn 0 d s = swapIn (x + d) x {i} :=
    add_right_cancel (e.trans (he {i}).symm)
  have es : z + swapIn 0 d {i} = swapIn (x + d) x s :=
    add_right_cancel ((add_right_comm ..).trans (e.trans (he s).symm))
  have hz : 0 ≤ z := swapIn_pred (P := fun _ r => 0 ≤ r) _ (add_nonneg hx hd) hx
  have hh := hf.cube hz (delta_nonneg hd s) (delta_nonneg hd {i}) (e.trans_le hc)
  rw [e, ei, es, delta_add d hi] at hh
  rw [hf.zero, sub_zero]
  linarith only [hh]

lemma add {g : (ι → ℝ) → ℝ} (hf : CubeCost f c) (hg : CubeCost g c) :
    CubeCost (fun x => f x + g x) c where
  zero := by rw [hf.zero, hg.zero, add_zero]
  cube hx hy hz h := by linarith only [hf.cube hx hy hz h, hg.cube hx hy hz h]

lemma remainder_endpoint [Fintype ι] (hf : CubeCost f c) (hc : 0 ≤ c) {s t : ℝ}
    (hs : s = 0 ∨ s = 1) (ht : t ∈ Set.Icc 0 1) :
    remainder f (s • c) (t • c) = remainder f 0 (|t - s| • c) := by
  rcases hs with rfl | rfl
  · rw [zero_smul, sub_zero, abs_of_nonneg ht.1]
  · have e : t • c + (1 - t) • c = (1:ℝ) • c := by rw [← add_smul, add_sub_cancel]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2), ← e]
    exact hf.remainder_down (smul_nonneg ht.1 hc) (smul_nonneg (sub_nonneg.mpr ht.2) hc)
      (e.trans (one_smul _ _)).le

end CubeCost

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
