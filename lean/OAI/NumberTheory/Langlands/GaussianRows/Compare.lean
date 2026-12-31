module

public import OAI.NumberTheory.Langlands.GaussianRows.Rows

/-!
# Gaussian comparison for submodular tests

`GaussianRows.compare` is a Sudakov–Fernique type comparison: ordering all
increment variances orders the expected value of submodular,
common-shift-invariant, positively homogeneous Lipschitz tests on
the sample path. In particular it applies to width (Paper 1 measurements).

There's no differentiation or approximation of the test. For a single
Gaussian innovation, submodularity favors moving two sets of coordinates
oppositely rather than together. We can force arbitrary admissible changes
of the variogram using such comparisons, at the expense of adding the same
auxiliary process (catalyst) to both sides. To cancel it, apply the comparison
repeatedly *with the same catalyst*, changing many copies one by one; the
catalyst has asymptotically negligible effect on the sum.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaussianRows

open MeasureTheory ProbabilityTheory

variable {I : Type} [Fintype I]

structure IsGauge (W : (I → ℝ) → ℝ) : Prop where
  lip : ∃ K, LipschitzWith K W
  shift (x : I → ℝ) (c : ℝ) : W (fun i => x i + c) = W x
  submod (x y : I → ℝ) : W (x ⊔ y) + W (x ⊓ y) ≤ W x + W y
  scale (x : I → ℝ) {c : ℝ} : 0 ≤ c → W (c • x) = c * W x

variable (W : (I → ℝ) → ℝ)

def val (X : GaussianRows I) (z : I → ℝ) : ℝ :=
  ∫ g, W (z + X.draw g) ∂std X.Col

/-- Comparison, uniformly over shifted tests. -/
def LeAt (X Y : GaussianRows I) : Prop :=
  val W X ≤ val W Y

namespace IsGauge

variable {W} (h : IsGauge W)

include h

theorem continuous : Continuous W :=
  h.lip.choose_spec.continuous

theorem zero : W 0 = 0 := by simpa using h.scale 0 (le_refl 0)

theorem integrable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → I → ℝ}
    (hf : Integrable f μ) : Integrable (fun a => W (f a)) μ := by
  obtain ⟨K,hK⟩ := h.lip
  apply (hf.norm.const_mul (K : ℝ)).mono'
    (h.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
  filter_upwards with a
  simpa only [h.zero, dist_zero_right] using hK.dist_le_mul (f a) 0

variable (X Y : GaussianRows I) (z : I → ℝ)

theorem integrable_draw_add :
    Integrable (fun g => W (z + X.draw g)) (std X.Col) :=
  h.integrable ((integrable_const z).add X.integrable_draw)

theorem val_congr_gram (hxy : X.gram = Y.gram) :
    val W X z = val W Y z := by
  have hc : Continuous (fun x => W (z + x)) :=
    h.continuous.comp (continuous_const.add continuous_id')
  unfold val
  rw [← integral_map X.continuous_draw.aemeasurable hc.aestronglyMeasurable,
    ← integral_map Y.continuous_draw.aemeasurable hc.aestronglyMeasurable,
    map_draw_congr _ _ hxy]

theorem val_anchor (i : I) : val W (X.anchor i) z = val W X z := by
  refine integral_congr_ae ?_
  filter_upwards with g
  rw [draw_anchor]
  simpa [sub_eq_add_neg, add_assoc] using! h.shift (z + X.draw g) (-X.draw g i)

theorem val_congr {X Y : GaussianRows I} (hxy : X.inc = Y.inc) :
    val W X = val W Y := by
  ext z
  cases isEmpty_or_nonempty I with
  | inl _ => exact h.val_congr_gram X Y z (Subsingleton.elim _ _)
  | inr hI =>
    obtain ⟨i⟩ := hI
    rw [← h.val_anchor X z i, ← h.val_anchor Y z i]
    apply h.val_congr_gram
    ext
    rw [gram_anchor, gram_anchor, hxy]

theorem integrable_cat :
    Integrable (fun p => W (z + X.draw p.1 + Y.draw p.2))
      ((std X.Col).prod (std Y.Col)) :=
  h.integrable (((integrable_const z).add (X.integrable_draw.comp_fst _)).add
    (Y.integrable_draw.comp_snd _))

theorem val_cat :
    val W (X.cat Y) z =
      ∫ g, val W Y (z + X.draw g) ∂std X.Col := by
  rw [val, ← (measurePreserving_sumPiEquivProdPi_symm
    (fun _ : X.Col ⊕ Y.Col => gaussianReal 0 1)).integral_comp
    (MeasurableEquiv.measurableEmbedding _)]
  change _ = ∫ g, ∫ f, W (z + X.draw g + Y.draw f) ∂std Y.Col ∂std X.Col
  rw [← integral_prod _ (h.integrable_cat X Y z)]
  refine integral_congr_ae ?_
  filter_upwards with p
  rw [draw_cat, add_assoc]
  rfl

theorem cat_left {X Y : GaussianRows I} (hxy : LeAt W X Y) (Z : GaussianRows I) :
    LeAt W (Z.cat X) (Z.cat Y) := by
  intro z
  rw [h.val_cat, h.val_cat]
  exact integral_mono (h.integrable_cat Z X z).integral_prod_left
    (h.integrable_cat Z Y z).integral_prod_left (fun _ => hxy _)

theorem val_scale {c : ℝ} (hc : 0 ≤ c) :
    val W (X.scale c) 0 = c * val W X 0 := by
  rw [val, val, ← integral_const_mul]
  simp_rw [zero_add, draw_scale, h.scale _ hc]

theorem val_oneCol (x : I → ℝ) :
    val W (oneCol x) z = ∫ t, W (z + t • x) ∂gaussianReal 0 1 := by
  have hc : Continuous (fun t : ℝ => W (z + t • x)) :=
    h.continuous.comp (continuous_const.add (continuous_id'.smul continuous_const))
  rw [← (measurePreserving_eval (fun _ : Unit => gaussianReal 0 1) ()).map_eq,
    integral_map (by exact (continuous_apply _).aemeasurable) hc.aestronglyMeasurable]
  simp_rw [val, draw_oneCol]

/-- Elementary comparison for a single Gaussian. -/
theorem oneCol_le (x y : I → ℝ) (hx : ∀ i, x i = |y i|) :
    LeAt W (oneCol x) (oneCol y) := by
  intro z
  have hs (a : I → ℝ) : val W (oneCol a) = val W (oneCol (-a)) :=
    h.val_congr (by ext; simp; ring)
  apply (show ∀ a b : ℝ, a+a ≤ b+b → a ≤ b from by intros; linarith)
  nth_rw 2 [hs x]
  nth_rw 2 [hs y]
  have hi (a) := h.integrable_draw_add (oneCol a) z
  rw [val, val, val, val, ← integral_add (hi x) (hi (-x)),
    ← integral_add (hi y) (hi (-y))]
  refine integral_mono ((hi x).add (hi (-x))) ((hi y).add (hi (-y))) ?_
  intro g
  simp only [draw_oneCol, smul_neg]
  generalize g () = t
  have hr := h.submod (z + t • y) (z + -(t • y))
  have habs : |t • y| = |t| • x := by ext; simp [hx, abs_mul]
  rw [← add_sup, ← add_inf] at hr
  change W (z + |t • y|) + _ ≤ _ at hr
  rw [show t • y ⊓ -(t • y) = -|t • y| from by change _ = -(t • y ⊔ -(t • y)); rw [neg_sup, neg_neg, inf_comm],
    habs] at hr
  rcases abs_cases t with h' | h'
  · rwa [h'.1] at hr
  · rw [h'.1, neg_smul, neg_neg, add_comm] at hr
    exact hr

/-- Comparison with a common summand, by induction on the mismatched
rows of the variograms. -/
private theorem catalytic (s : Finset I) (he : ∀ i ∉ s, ∀ j, X.inc i j = Y.inc i j)
    (hle : ∀ i j, X.inc i j ≤ Y.inc i j) :
    ∃ Z, LeAt W (X.cat Z) (Y.cat Z) := by
  classical
  induction s using Finset.induction_on generalizing X Y with
  | empty =>
    refine ⟨oneCol 0, le_of_eq (h.val_congr ?_)⟩
    ext; simp [he]
  | @insert i s hi ih =>
    let x := fun j => if j = i then 1 else (Y.inc i j - X.inc i j) / 4
    let y := fun j => if j = i then (-1 : ℝ) else x j
    let A := X.cat (oneCol y)
    let B := Y.cat (oneCol x)
    have hei (j) : A.inc i j = B.inc i j := by
      rcases eq_or_ne j i with rfl | hji
      · simp
      · simp [A, B, x, y, hji]
        ring
    have hei' (j) : A.inc j i = B.inc j i := by rw [inc_comm, hei, inc_comm]
    obtain ⟨Z, hZ⟩ := ih A B
      (fun j hj k => by
        rcases eq_or_ne j i with rfl | hji; · exact hei _
        rcases eq_or_ne k i with rfl | hki; · exact hei' _
        simp [A, B, y, hji, hki, he j (by simp [hji,hj])])
      (fun j k => by
        rcases eq_or_ne j i with rfl | hji; · exact (hei _).le
        rcases eq_or_ne k i with rfl | hki; · exact (hei' _).le
        simp [A,B, y,hji,hki,hle])
    have hy (j) : x j = |y j| := by
      simp only [x, y]; split
      · norm_num
      · rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr (hle _ _)) (by norm_num))]
    refine ⟨Z.cat (oneCol x), ?_⟩
    calc
      val W (X.cat (Z.cat (oneCol x)))
        ≤ val W (X.cat (Z.cat (oneCol y))) := h.cat_left (h.cat_left (h.oneCol_le x y hy) Z) X
      _ = val W (A.cat Z) := h.val_congr (by ext; simp only [A, inc_cat]; ring)
      _ ≤ val W (B.cat Z) := hZ
      _ = val W (Y.cat (Z.cat (oneCol x))) :=
        h.val_congr (by ext; simp only [B, inc_cat]; ring)

private theorem amplify (Z : GaussianRows I) (hxy : LeAt W (X.cat Z) (Y.cat Z)) (n : ℕ) :
    LeAt W ((X.scale (Real.sqrt n)).cat Z) ((Y.scale (Real.sqrt n)).cat Z) := by
  induction n with
  | zero => exact le_of_eq (h.val_congr (by ext; simp))
  | succ n ih =>
    calc
      val W ((X.scale (Real.sqrt (n+1 : ℕ))).cat Z)
        = val W (X.cat ((X.scale (Real.sqrt n)).cat Z)) :=
          h.val_congr (by ext; simp (disch := positivity) [Real.sq_sqrt]; ring)
      _ ≤ val W (X.cat ((Y.scale (Real.sqrt n)).cat Z)) := h.cat_left ih X
      _ = val W ((Y.scale (Real.sqrt n)).cat (X.cat Z)) :=
        h.val_congr (by ext; simp only [inc_cat]; ring)
      _ ≤ val W ((Y.scale (Real.sqrt n)).cat (Y.cat Z)) := h.cat_left hxy _
      _ = val W ((Y.scale (Real.sqrt (n+1 : ℕ))).cat Z) :=
        h.val_congr (by ext; simp (disch := positivity) [Real.sq_sqrt]; ring)

theorem abs_val_sub {K} (hk : LipschitzWith K W) (w : I → ℝ) :
    |val W X z - val W X w| ≤ K * dist z w := by
  rw [val, val, ← integral_sub (h.integrable_draw_add ..) (h.integrable_draw_add ..)]
  apply (abs_integral_le_integral_abs).trans
  exact (integral_mono
    ((h.integrable_draw_add X z).sub (h.integrable_draw_add X w)).abs
    (integrable_const (K * dist z w)) (fun g => by
      simpa [Real.dist_eq] using hk.dist_le_mul (z + X.draw g) (w + X.draw g))).trans (by simp)

theorem abs_val_cat_sub {K} (hk : LipschitzWith K W) :
    |val W (X.cat Y) 0 - val W X 0| ≤ ∫ g, K * ‖Y.draw g‖ ∂std Y.Col := by
  have e : (X.cat Y).inc = (Y.cat X).inc := by ext; rw [inc_cat, inc_cat, add_comm]
  rw [h.val_congr e, h.val_cat]
  have hi : Integrable (fun g => val W X (0 + Y.draw g)) (std Y.Col) :=
    (h.integrable_cat Y X 0).integral_prod_left
  conv_lhs =>
    rhs
    rw [show val W X 0 = ∫ _, val W X 0 ∂std Y.Col from by simp]
  rw [← integral_sub hi (integrable_const _)]
  refine abs_integral_le_integral_abs.trans (integral_mono
    (hi.sub (integrable_const _)).abs (Y.integrable_draw.norm.const_mul _) ?_)
  intro g
  simpa using h.abs_val_sub X (0 + Y.draw g) hk 0

end IsGauge

/-- Gaussian comparison for shift-invariant submodular tests. -/
theorem compare {W : (I → ℝ) → ℝ} (h : IsGauge W) {X Y : GaussianRows I}
    (hxy : ∀ i j, X.inc i j ≤ Y.inc i j) :
    val W X 0 ≤ val W Y 0 := by
  obtain ⟨Z, hZ⟩ := h.catalytic X Y Finset.univ (by simp) hxy
  obtain ⟨K,hk⟩ := h.lip
  let c := ∫ g, K * ‖Z.draw g‖ ∂std Z.Col
  by_contra! hn
  obtain ⟨n, hn'⟩ := exists_nat_gt (2*c / (val W X 0 - val W Y 0))
  have hn' := (div_lt_iff₀ (sub_pos.mpr hn)).mp hn'
  have hstep := h.amplify X Y Z hZ (n ^ 2) 0
  rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _)] at hstep
  have h₁ := (abs_le.mp (h.abs_val_cat_sub (X.scale n) Z hk)).1
  have h₂ := (abs_le.mp (h.abs_val_cat_sub (Y.scale n) Z hk)).2
  rw [h.val_scale _ (Nat.cast_nonneg _)] at h₁ h₂
  dsimp [c] at hn'
  linarith

end OAI.NumberTheory.Langlands.GaussianRows
