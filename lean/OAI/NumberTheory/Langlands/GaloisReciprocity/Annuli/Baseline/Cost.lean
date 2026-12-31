module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Baseline.LocalAPI

/-!
# Clipping and changing widths

Cf. Paper 8 F4 and F9. Comparing a marginal of cost to that next to a scalar.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped Classical

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Baseline

variable {B : Type} {c : ℝ} {μ : B → Measure Scores} {χ : B → ℝ} {b : Width B → ℝ}

/-- Constant width. -/
def const (t : ℝ) : Width B := fun _ _ ↦ t

lemma admissible_const {t : ℝ} (ht : t ∈ Set.Icc 0 c) :
    Admissible c (const t : Width B) where
  meas _ := measurable_const
  range _ _ := ht
  mono _ _ _ := monotone_const

lemma Laws.const_zero (h : Laws c μ χ b) {t : ℝ} (ht : t ∈ Set.Icc 0 c) : b (const t) = 0 :=
  h.common _ measurable_const (fun _ ↦ ht)

variable {v w : Width B}

lemma Admissible.inf (hv : Admissible c v) (hw : Admissible c w) :
    Admissible c (v ⊓ w) where
  meas i := (hv.meas i).inf (hw.meas i)
  range i s :=
    ⟨le_inf (hv.range i s).1 (hw.range i s).1, inf_le_of_left_le (hv.range i s).2⟩
  mono i p r := (hv.mono i p r).inf (hw.mono i p r)

lemma Admissible.sup (hv : Admissible c v) (hw : Admissible c w) :
    Admissible c (v ⊔ w) where
  meas i := (hv.meas i).sup (hw.meas i)
  range i s :=
    ⟨le_sup_of_le_left (hv.range i s).1, sup_le (hv.range i s).2 (hw.range i s).2⟩
  mono i p r := (hv.mono i p r).sup (hw.mono i p r)

private lemma Admissible.patch (hv : Admissible c v) (hw : Admissible c w)
    (q : B → Prop) [DecidablePred q] :
    Admissible c (fun i ↦ if q i then v i else w i) where
  meas i := by split <;> [exact hv.meas _; exact hw.meas _]
  range i s := by split <;> [exact hv.range _ _; exact hw.range _ _]
  mono i p r := by
    by_cases hi : q i
    · simpa [hi] using hv.mono i p r
    · simpa [hi] using hw.mono i p r

private lemma Admissible.int_sq (hw : Admissible c w) (i : B) (ν : Measure Scores)
    [IsFiniteMeasure ν] (t : ℝ) :
    Integrable (fun s => (w i s - t)^2) ν := by
  have hm := (hw.meas i).sub_const t
  apply (integrable_const ((c + |t|)^2)).mono' ((hm.pow_const 2).aestronglyMeasurable)
  filter_upwards with s
  simp only [Real.norm_eq_abs, abs_pow]
  apply pow_le_pow_left₀ (abs_nonneg _)
  exact (abs_sub _ _).trans (add_le_add_left
    ((abs_of_nonneg (hw.range i s).1).trans_le (hw.range i s).2) _)

/-- Moving widths uniformly outwards from one scalar endpoint. Bound each marginal
on its own by the scalar comparison value. -/
private lemma Laws.outward [Fintype B] (h : Laws c μ χ b)
    (hv : Admissible c v) (hw : Admissible c w) {t : ℝ} (ht : t ∈ Set.Icc 0 c)
    (hle : (const t ≤ v ∧ v ≤ w) ∨ (w ≤ v ∧ v ≤ const t))
    {Q : ℝ}
    (hQ : ∀ i, (∫ s, (w i s - t)^2 - (v i s - t)^2 ∂(μ i)) ≤ Q) :
    b w - b v ≤ (∑ i, χ i) * Q := by
  let x (A : Finset B) : Width B := fun i ↦ if i ∈ A then w i else v i
  suffices ∀ A, b (x A) - b v ≤ (∑ i ∈ A, χ i) * Q by
    simpa [x] using this Finset.univ
  intro A
  induction A using Finset.induction_on with
  | empty => simp [x]
  | @insert i A hi IH =>
    rw [Finset.sum_insert hi, add_mul, ← sub_add_sub_cancel (b _) (b (x A)) (b v)]
    refine add_le_add ?_ IH
    let v₁ : Width B := fun j ↦ if j = i then v j else const t j
    let w₁ : Width B := fun j ↦ if j = i then w j else const t j
    have hv₁ : Admissible c v₁ := hv.patch (admissible_const ht) _
    have hw₁ : Admissible c w₁ := hw.patch (admissible_const ht) _
    have hx : Admissible c (x A) := hw.patch hv _
    apply le_trans (b := b w₁ - b v₁)
    · have hs := h.submodular hx hw₁
      rcases hle with ⟨htv,hvw⟩ | ⟨hwv,hvt⟩
      · have pair (j : B) :
            (x A ⊓ w₁) j = v₁ j ∧ (x A ⊔ w₁) j = x (insert i A) j := by
          by_cases hj : j = i
          · subst j
            simpa [x, w₁, v₁, hi] using hvw i
          · by_cases ha : j ∈ A
            · simpa [x, w₁, v₁, hj, ha] using (htv j).trans (hvw j)
            · simpa [x, w₁, v₁, hj, ha] using htv j
        rw [funext (fun j ↦ (pair j).1), funext (fun j ↦ (pair j).2)] at hs
        linarith only [hs]
      · have pair (j : B) :
            (x A ⊓ w₁) j = x (insert i A) j ∧ (x A ⊔ w₁) j = v₁ j := by
          by_cases hj : j = i
          · subst j
            simpa [x, w₁, v₁, hi] using hwv i
          · by_cases ha : j ∈ A
            · simpa [x, w₁, v₁, hj, ha] using (hwv j).trans (hvt j)
            · simpa [x, w₁, v₁, hj, ha] using hvt j
        rw [funext (fun j ↦ (pair j).1), funext (fun j ↦ (pair j).2)] at hs
        linarith only [hs]
    · let := h.prob i
      rw [h.single hw₁ i t ht (fun j hj _ ↦ by simp [w₁, hj, const]),
          h.single hv₁ i t ht (fun j hj _ ↦ by simp [v₁, hj, const]), ← mul_sub,
          ← integral_sub (hw₁.int_sq i (μ i) t) (hv₁.int_sq i (μ i) t)]
      exact mul_le_mul_of_nonneg_left (by simpa [v₁,w₁] using hQ i) (h.nonneg _)

private lemma of_quadratic (f : ℝ → ℝ) (C : ℝ) (hc : 0 ≤ c)
    (hC : ∀ x y, 0 ≤ x → x ≤ y → y ≤ c → f y - f x ≤ C * (y-x)^2) :
    f c ≤ f 0 := by
  have hn : ∀ (n : ℕ) (x y : ℝ), 0 ≤ x → x ≤ y → y ≤ c →
      f y - f x ≤ C * (y-x)^2 / 2^n := by
    intro n
    induction n with
    | zero => simpa using hC
    | succ n IH =>
      intro x y hx hxy hy
      let z := (x+y)/2
      have hxz : x ≤ z := by unfold z; linarith only [hxy]
      have hzy : z ≤ y := by unfold z; linarith only [hxy]
      rw [← sub_add_sub_cancel (f y) (f z) (f x)]
      apply le_trans (add_le_add (IH z y (hx.trans hxz) hzy hy)
        (IH x z hx hxz (hzy.trans hy)))
      unfold z
      rw [pow_succ]
      exact le_of_eq (by ring)
  exact sub_nonpos.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)))
    (fun n ↦ hn n 0 c le_rfl hc le_rfl))

variable [Fintype B]

lemma Laws.nonneg_cost (h : Laws c μ χ b) (hc : 0 ≤ c)
    (hv : Admissible c v) : 0 ≤ b v := by
  let w (x : ℝ) := v ⊔ const x
  have adm (x : ℝ) (hx : x ∈ Set.Icc 0 c) : Admissible c (w x) :=
    hv.sup (admissible_const hx)
  have hc' : c ∈ Set.Icc 0 c := ⟨hc,le_rfl⟩
  suffices b (w c) ≤ b (w 0) by
    have endp : w c = const c := sup_eq_right.mpr (fun i s ↦ (hv.range i s).2)
    have start : w 0 = v := sup_eq_left.mpr (fun i s ↦ (hv.range i s).1)
    rwa [endp, start, h.const_zero hc'] at this
  refine of_quadratic (fun x ↦ b (w x)) (∑ i, χ i) hc ?_
  intro x y hx hxy hy
  have mx : x ∈ Set.Icc 0 c := ⟨hx, hxy.trans hy⟩
  have my : y ∈ Set.Icc 0 c := ⟨hx.trans hxy, hy⟩
  have ww : w x ≤ w y := sup_le_sup le_rfl (fun _ _ ↦ hxy)
  apply h.outward (adm x mx) (adm y my) mx (Or.inl ⟨le_sup_right, ww⟩)
  intro i
  let := h.prob i
  have bound : ∀ a : ℝ,
      (max a y - x)^2 - (max a x - x)^2 ≤ (y-x)^2 := by
    intro a
    rcases le_total a y with h' | h'
    · rw [max_eq_right h']
      exact sub_le_self _ (sq_nonneg _)
    · rw [max_eq_left h', max_eq_left (hxy.trans h'), sub_self]
      exact sq_nonneg _
  apply (integral_mono (((adm y my).int_sq i (μ i) x).sub ((adm x mx).int_sq i (μ i) x))
    (integrable_const _) (fun s ↦ bound (v i s))).trans
  simp

lemma Laws.clip_le (h : Laws c μ χ b) (hv : Admissible c v)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 c) (hy : y ∈ Set.Icc 0 c) :
    b (const x ⊔ (const y ⊓ v)) ≤ b v := by
  have hc := hx.1.trans hx.2
  have ax := admissible_const (B := B) hx
  have ay := admissible_const (B := B) hy
  have h1 := h.submodular ay hv
  have h2 := h.submodular ax (ay.inf hv)
  rw [h.const_zero hy] at h1
  rw [h.const_zero hx] at h2
  linarith only [h1, h2, h.nonneg_cost hc (ay.sup hv),
    h.nonneg_cost hc (ax.inf (ay.inf hv))]

omit [Fintype B] in
lemma Admissible.int_diff (hv : Admissible c v) (hw : Admissible c w)
    (i : B) (ν : Measure Scores) [IsFiniteMeasure ν] :
    Integrable (fun s ↦ |v i s - w i s|) ν := by
  apply (integrable_const c).mono' _ _
  · exact ((hv.meas i).sub (hw.meas i)).norm.aestronglyMeasurable
  · filter_upwards with s
    simp only [Real.norm_eq_abs, abs_abs]
    rcases hv.range i s with ⟨h1,h2⟩
    rcases hw.range i s with ⟨h3,h4⟩
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma sup_pair_bound {x y a b : ℝ}
    (ha : a ∈ Set.Icc x y) (hb : b ∈ Set.Icc x y) :
    (max a b - x)^2 - (a-x)^2 ≤ 2*(y-x)*|a-b| ∧
    (b-y)^2 - (max a b - y)^2 ≤ 2*(y-x)*|a-b| := by
  rcases ha with ⟨ha,ha'⟩
  rcases hb with ⟨hb,hb'⟩
  have H : 0 ≤ 2*(y-x)*|a-b| :=
    mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (ha.trans ha'))) (abs_nonneg _)
  rcases le_total a b with h | h
  · rw [max_eq_right h, sub_self]
    refine ⟨?_, H⟩
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have : 0 ≤ 2*y - a - b := by linarith
    linarith only [mul_nonneg (sub_nonneg.mpr h) this]
  · rw [max_eq_left h, sub_self]
    refine ⟨H, ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have : 0 ≤ a + b - 2*x := by linarith
    linarith only [mul_nonneg (sub_nonneg.mpr h) this]

/-- Lipschitz comparison of cost after clipping. -/
lemma Laws.change_le (h : Laws c μ χ b)
    (hv : Admissible c v) (hw : Admissible c w)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ c)
    (hv' : ∀ i s, v i s ∈ Set.Icc x y)
    (hw' : ∀ i s, w i s ∈ Set.Icc x y)
    {e : ℝ}
    (he : ∀ i, ∫ s, |v i s - w i s| ∂(μ i) ≤ e) :
    b w - b v ≤ (∑ i, χ i) * (4 * (y-x) * e) := by
  let Q := 2 * (y-x) * e
  have hQ (i : B) : ∫ s, 2 * (y-x) * |v i s - w i s| ∂(μ i) ≤ Q := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (he i) (by have := sub_nonneg.mpr hxy; positivity)
  have h1 : b (v ⊔ w) - b v ≤ (∑ i, χ i) * Q := by
    apply h.outward hv (hv.sup hw) (t := x) ⟨hx, hxy.trans hy⟩
      (Or.inl ⟨fun i s ↦ (hv' i s).1, le_sup_left⟩)
    intro i
    let := h.prob i
    exact (integral_mono (((hv.sup hw).int_sq i (μ i) x).sub (hv.int_sq i (μ i) x))
      ((hv.int_diff hw i (μ i)).const_mul _)
      (fun s ↦ (sup_pair_bound (hv' i s) (hw' i s)).1)).trans (hQ i)
  have h2 : b w - b (v ⊔ w) ≤ (∑ i, χ i) * Q := by
    have upper : v ⊔ w ≤ const y := fun i s ↦ max_le (hv' i s).2 (hw' i s).2
    apply h.outward (hv.sup hw) hw (t := y) ⟨hx.trans hxy, hy⟩
      (Or.inr ⟨le_sup_right, upper⟩)
    intro i
    let := h.prob i
    exact (integral_mono ((hw.int_sq i (μ i) y).sub ((hv.sup hw).int_sq i (μ i) y))
      ((hv.int_diff hw i (μ i)).const_mul _)
      (fun s ↦ (sup_pair_bound (hv' i s) (hw' i s)).2)).trans (hQ i)
  dsimp [Q] at h1 h2
  linarith only [h1,h2]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Baseline
