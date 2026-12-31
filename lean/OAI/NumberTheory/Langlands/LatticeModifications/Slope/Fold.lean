module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slope.Tent
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Tropical reparametrization of a grid

Fold each positive half-coordinate faster (`q`). A germ of concave
functions remains concave under this change if a weighted normal test
holds near every folded coordinate hyperplane.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Slope

open Set Filter Topology

variable {α : Type} [DecidableEq α]

def slope (q : ℝ) (x : ℝ) := if x ≤ 0 then x else q * x

def fold (q : α → ℝ) (s : Finset α) (x : α → ℝ) (i : α) :=
  if i ∈ s then slope (q i) (x i) else x i

/-- Weighted normal inequality at arbitrarily small steps. -/
def Cusp (f : (α → ℝ) → ℝ) (x : α → ℝ) (i : α) (q : ℝ) : Prop :=
  ∃ᶠ t in 𝓝[>] (0 : ℝ),
    q * f (x + Pi.single i t) + f (x - Pi.single i t) ≤ (1+q) * f x

def Tent (f : (α → ℝ) → ℝ) : Prop :=
  ∃ D, 0 ∈ D ∧ IsOpen D ∧ ContinuousOn f D ∧ ConcaveOn ℝ D f

@[simp] lemma slope_zero (q : ℝ) : slope q 0 = 0 := by simp [slope]
lemma slope_pos (q : ℝ) {x} (h : 0 ≤ x) : slope q x = q * x := by
  rcases h.eq_or_lt with rfl|hx <;> simp [slope, *]
lemma slope_neg (q : ℝ) {x} (h : x ≤ 0) : slope q x = x := ite_eq_left h

@[simp] lemma fold_zero (q : α → ℝ) (s) : fold q s 0 = 0 := by ext; simp [fold]

lemma slope_cont (q) : Continuous (slope q) := by
  unfold slope
  refine Continuous.if_le continuous_id (continuous_const.mul continuous_id)
    continuous_id continuous_const ?_
  rintro x (rfl : x = 0); simp

lemma fold_cont (q : α → ℝ) (s) : Continuous (fold q s) := by
  refine continuous_pi fun i => ?_
  by_cases hi : i ∈ s
  · simpa [fold, hi, Function.comp_def] using (slope_cont (q i)).comp (continuous_apply i)
  · simpa [fold, hi] using (continuous_apply i : Continuous (fun x : α → ℝ => x i))

variable {q : α → ℝ} {s : Finset α} {i : α}

lemma fold_insert (hi : i ∉ s) : fold q (insert i s) = fold q s ∘ fold q {i} := by
  ext x j
  rcases eq_or_ne j i with rfl|h <;> simp [fold, *]

lemma fold_step (hi : i ∉ s) (x t) :
    fold q s (x + Pi.single i t) = fold q s x + Pi.single i t := by
  ext j
  rcases eq_or_ne j i with rfl|h <;> simp [fold, *, Pi.single_eq_of_ne]

lemma cusp_fold {f : (α → ℝ) → ℝ} {x : α → ℝ} (hi : i ∉ s)
    (h : Cusp f (fold q s x) i (q i)) : Cusp (f ∘ fold q s) x i (q i) :=
  h.mono fun t ht => by simpa [sub_eq_add_neg, ← Pi.single_neg, fold_step hi] using ht

lemma fold_side (i : α) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {x y : α → ℝ}
    (h : (0 ≤ x i ∧ 0 ≤ y i) ∨ (x i ≤ 0 ∧ y i ≤ 0)) :
    fold q {i} (a • x + b • y) = a • fold q {i} x + b • fold q {i} y := by
  ext j
  by_cases hj : j = i
  · subst j; simp [fold]
    rcases h with h|h
    · rw [slope_pos _ (add_nonneg (mul_nonneg ha h.1) (mul_nonneg hb h.2)), slope_pos _ h.1,
        slope_pos _ h.2]
      ring
    · rw [slope_neg _ (add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha h.1)
        (mul_nonpos_of_nonneg_of_nonpos hb h.2)), slope_neg _ h.1, slope_neg _ h.2]
  · simp [fold, hj]

lemma fold_step_self {x : α → ℝ} (hx : x i = 0) (t : ℝ) :
    fold q {i} (x + t • Pi.single i 1) = x + slope (q i) t • Pi.single i 1 := by
  ext j
  rcases eq_or_ne j i with rfl|h <;> simp [fold, *, Pi.single_eq_of_ne]

omit [DecidableEq α] in
lemma prolong {D : Set (α → ℝ)} {f} (hf : ConcaveOn ℝ D f)
    {x v : α → ℝ} {s t : ℝ} (hx : x ∈ D) (hv : x + t • v ∈ D)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : 0 < t) :
    s * (f (x + t • v) - f x) ≤ t * (f (x + s • v) - f x) := by
  have h1 : 0 ≤ s / t := div_nonneg hs ht.le
  have h2 : 0 ≤ 1 - s / t := sub_nonneg.mpr ((div_le_one ht).mpr hst)
  have h := hf.2 hx hv h2 h1 (by ring)
  simp only [smul_eq_mul] at h
  rw [smul_add, smul_smul, div_mul_cancel₀ _ ht.ne', ← add_assoc, ← add_smul,
    sub_add_cancel, one_smul] at h
  field_simp at h
  linarith

variable [Fintype α]

variable {f : (α → ℝ) → ℝ}

lemma test_fold (hq : 1 ≤ q i) {D} (hf : ConcaveOn ℝ D f) {x} (hx : D ∈ 𝓝 x) (h0 : x i = 0)
    (h : Cusp f x i (q i)) :
    Test (f ∘ fold q {i}) x (Pi.single i 1) := by
  let v : α → ℝ := Pi.single i 1
  have hD : ∀ᶠ t in 𝓝[>] (0 : ℝ), x + (q i * t) • v ∈ D := by
    have : Continuous fun t => x + (q i * t) • v := by fun_prop
    exact this.continuousWithinAt (by simpa using hx)
  refine (h.and_eventually (eventually_mem_nhdsWithin.and hD)).mono ?_
  rintro t ⟨cusp, (ht : 0 < t), hmem⟩
  have hst : t ≤ q i * t := le_mul_of_one_le_left ht.le hq
  have a := prolong hf (mem_of_mem_nhds hx) hmem ht.le hst (ht.trans_le hst)
  have b : f (x + (q i * t) • v) - f x ≤ q i * (f (x + t • v) - f x) :=
    le_of_mul_le_mul_left (by nlinarith [a]) ht
  have hzero : fold q {i} x = x := by simpa using fold_step_self (q := q) h0 0
  simp only [Function.comp_apply, sub_eq_add_neg, ← neg_smul, fold_step_self h0,
    slope_pos _ ht.le, slope_neg _ (neg_nonpos.mpr ht.le), hzero]
  have cv : t • v = Pi.single i t := by simp [v, ← Pi.single_smul]
  rw [← cv, sub_eq_add_neg, ← neg_smul] at cusp
  change f (x + _ • v) + f (x + _ • v) ≤ _
  linarith

lemma tent_one (hq : 1 ≤ q i) (hf : Tent f)
    (normal : ∀ᶠ x : α → ℝ in 𝓝 0, x i = 0 → Cusp f x i (q i)) :
    Tent (f ∘ fold q {i}) := by
  obtain ⟨D, hzero, op, cont, conc⟩ := hf
  have hmem := op.mem_nhds hzero
  have hfold : ∀ᶠ x in 𝓝 0, fold q {i} x ∈ D :=
    (fold_cont q {i}).continuousAt (by simpa using hmem)
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp <|
    (eventually_mem_set.mpr hmem).and (hfold.and normal)
  have cg := cont.comp (fold_cont q {i}).continuousOn (s := Metric.ball 0 r)
    (fun _ hx => (h hx).2.1)
  refine ⟨_, Metric.mem_ball_self hr, Metric.isOpen_ball, cg, ?_⟩
  refine seam (convex_ball _ _) Metric.isOpen_ball cg (LinearMap.proj i)
    (continuous_apply i) (Pi.single i 1) (by simp) ?_ ?_
  · intro y z hy hz signs a b ha hb hab
    rw [Function.comp_apply (x := a • y + _), fold_side i ha hb signs]
    exact conc.2 (h hy).2.1 (h hz).2.1 ha hb hab
  · intro x hx h0
    exact test_fold hq conc (op.mem_nhds (h hx).1) h0 ((h hx).2.2 h0)

/-- The speed-up in all the positive half-coordinates retains germ concavity. -/
theorem fold_tent (hq : 1 ≤ q) (hf : Tent f)
    (normal : ∀ᶠ x : α → ℝ in 𝓝 0, ∀ i, x i = 0 → Cusp f x i (q i))
    (s : Finset α) : Tent (f ∘ fold q s) := by
  induction s using Finset.induction_on with
  | empty =>
    have : fold q ∅ = id := by ext; simp [fold]
    simpa [this]
  | @insert i s hi ih =>
    rw [fold_insert hi, ← Function.comp_assoc]
    refine tent_one (hq i) ih ?_
    have ht : Tendsto (fold q s) (𝓝 0) (𝓝 0) := by simpa using (fold_cont q s).tendsto 0
    filter_upwards [ht.eventually normal] with x hx hzero
    exact cusp_fold hi (hx i (by simp [fold, hi, hzero]))

lemma fold_push (q : α → ℝ) {v : α → ℝ} (hv : 0 ≤ v) {t : ℝ} (ht : 0 ≤ t) :
    fold q Finset.univ (t • v) = t • (q * v) := by
  ext i
  have := mul_nonneg ht (hv i)
  simp only [fold, Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul, Pi.mul_apply,
    slope_pos _ this]
  ring

lemma fold_pull (q : α → ℝ) {v : α → ℝ} (hv : 0 ≤ v) {t : ℝ} (ht : 0 ≤ t) :
    fold q Finset.univ (-(t • v)) = -(t • v) := by
  ext i
  simp [fold, slope_neg _ (neg_nonpos.mpr (mul_nonneg ht (hv i)))]

theorem across (hq : 1 ≤ q) {D} (m : 0 ∈ D) (op : IsOpen D) (cont : ContinuousOn f D)
    (conc : ConcaveOn ℝ D f)
    (normal : ∀ᶠ x : α → ℝ in 𝓝 0, ∀ i, x i = 0 → Cusp f x i (q i))
    {v : α → ℝ} (hv : 0 ≤ v) {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (m₁ : t • (q * v) ∈ D) (m₂ : -(s • v) ∈ D) :
    s * (f (t • (q * v)) - f 0) ≤ t * (f 0 - f (-(s • v))) := by
  obtain ⟨B, m', op', _, conc'⟩ :=
    fold_tent hq ⟨D, m, op, cont, conc⟩ normal Finset.univ
  have a := ray_both 0 v (eventually_mem_set.mpr (op'.mem_nhds m'))
  simp only [zero_add, zero_sub] at a
  have b := eventually_mem_set.mpr (Ioc_mem_nhdsGT (lt_min ht hs))
  obtain ⟨r, ⟨hr, hmin⟩, mp, mn⟩ := (b.and a).exists
  have mid := conc'.2 mp mn (show 0 ≤ (1:ℝ)/2 by norm_num)
    (show 0 ≤ (1:ℝ)/2 by norm_num) (by norm_num)
  simp only [smul_neg, add_neg_cancel, Function.comp_apply, fold_push q hv hr.le, fold_pull q hv hr.le,
    fold_zero, smul_eq_mul] at mid
  have mt := prolong conc m (v := q * v) (by simpa using m₁) hr.le
    (le_min_iff.mp hmin).1 ht
  have ms := prolong conc m (v := -v) (by simpa using m₂) hr.le
    (le_min_iff.mp hmin).2 hs
  simp only [zero_add, smul_neg] at mt ms
  apply le_of_mul_le_mul_left _ hr
  linarith only [mul_le_mul_of_nonneg_left mt hs.le, mul_le_mul_of_nonneg_left ms ht.le,
    mul_le_mul_of_nonneg_left mid (mul_nonneg hs.le ht.le)]

end OAI.NumberTheory.Langlands.LatticeModifications.Slope
