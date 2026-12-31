module

public import OAI.Analysis.Langlands.FourierDefs
import OAI.Analysis.Langlands.FourierBasic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Exact time windows

Construct continuous positive envelopes with prescribed real Fourier zeros
(at a reciprocal-square summable sequence), comparable to tails of given
exponential rate and log-Lipschitz.

Start with `exp (-a * |x|)`, successively convolve by fair signs at
`±π/(2t)` for each desired zero `t`. The cosine-hyperbolic bound controls
tails throughout. For an elementary passage to the limit, downscale at
each step to arrange monotone convergence, then renormalize.
-/

open OAI.Analysis.Langlands

open MeasureTheory Set Filter Real
open scoped Topology

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve

/-- A time window with exponential tails both ways. -/
public structure IsWindow (a : ℝ) (f : ℝ → ℝ) : Prop where
  pos (x) : 0 < f x
  lip (x y) : exp (-a * |x - y|) * f x ≤ f y
  upper : ∃ C, ∀ x, f x ≤ C * exp (-a * |x|)
  integral : ∫ x, f x = 1

variable {a : ℝ} {f : ℝ → ℝ}

public lemma integrable_exp_neg_abs (ha : 0 < a) : Integrable (fun x => exp (-a * |x|)) := by
  rw [← integrableOn_univ, ← (Iic_union_Ioi : Iic (0 : ℝ) ∪ _ = _)]
  apply IntegrableOn.union
  · exact (integrableOn_exp_mul_Iic ha 0).congr_fun
      (fun x hx => by rw [abs_of_nonpos hx, neg_mul_neg]) measurableSet_Iic
  · exact (integrableOn_exp_mul_Ioi (neg_lt_zero.2 ha) 0).congr_fun
      (fun x hx => by rw [abs_of_pos hx]) measurableSet_Ioi

public lemma IsWindow.continuous (h : IsWindow a f) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have e : Tendsto (fun y => exp (-a * |x - y|)) (𝓝 x) (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := -a)).mul
      ((tendsto_const_nhds (x := x)).sub (tendsto_id : Tendsto _ (𝓝 x) (𝓝 x))).abs).rexp
  have hu := (tendsto_const_nhds (x := f x)).div e one_ne_zero
  rw [div_one] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using e.mul_const (f x)) hu
    (h.lip x) (fun y => (le_div_iff₀ (exp_pos _)).2 (by
      rw [mul_comm, abs_sub_comm]; exact h.lip ..))

public lemma IsWindow.integrable (h : IsWindow a f) : Integrable f :=
  by_contradiction fun hn => one_ne_zero (h.integral.symm.trans (integral_undef hn))

private def coeff (a t : ℝ) := exp (-((a * t) ^ 2 / 2)) / 2

private def nextW (a t : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  coeff a t * (f (x - t) + f (x - -t))

private structure Shape (a : ℝ) (f : ℝ → ℝ) : Prop where
  int : Integrable f
  nn (x) : 0 ≤ f x
  lip (x y) : exp (-a * |x - y|) * f x ≤ f y
  shr (t x) : nextW a t f x ≤ f x

private lemma coeff_nonneg (a t) : 0 ≤ coeff a t := by unfold coeff; positivity

private lemma next_exp (a t b : ℝ) (hb : b ^ 2 = a ^ 2) (x) :
    nextW a t (fun x => exp (b * x)) x ≤ exp (b * x) := by
  have h := cosh_le_exp_half_sq (b * t)
  rw [mul_pow, hb, ← mul_pow] at h
  calc
    _ = exp (b * x) * exp (-((a * t) ^ 2 / 2)) * cosh (b * t) := by
      simp only [nextW, coeff]
      rw [sub_eq_add_neg x t, sub_neg_eq_add, mul_add b, mul_add b, Real.exp_add, Real.exp_add,
        mul_neg, cosh_eq]
      ring
    _ ≤ exp (b * x) * exp (-((a * t) ^ 2 / 2)) * exp ((a * t) ^ 2 / 2) := by gcongr
    _ = _ := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, exp_zero, mul_one]

private lemma next_mono (a t) : Monotone (nextW a t) :=
  fun _ _ h _ => mul_le_mul_of_nonneg_left (add_le_add (h _) (h _)) (coeff_nonneg _ _)

private lemma shape_exp (ha : 0 < a) : Shape a (fun x => exp (-a * |x|)) where
  int := integrable_exp_neg_abs ha
  nn _ := (exp_pos _).le
  lip x y := by
    rw [← Real.exp_add, exp_le_exp, ← mul_add, add_comm _ |x|, abs_sub_comm]
    exact mul_le_mul_of_nonpos_left (by simpa using abs_add_le x (y - x)) (by linarith)
  shr t x := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
      apply le_trans _ (next_exp a t (-a) (neg_sq _) x)
      exact next_mono _ _ (fun z => exp_le_exp.2
        (mul_le_mul_of_nonpos_left (le_abs_self z) (by linarith))) x
    · rw [abs_of_nonpos h, neg_mul_neg]
      apply le_trans _ (next_exp a t a rfl x)
      exact next_mono _ _ (fun z => exp_le_exp.2 (by nlinarith [neg_abs_le z])) x

private lemma Shape.next (h : Shape a f) (t) : Shape a (nextW a t f) where
  int := ((h.int.comp_sub_right _).add (h.int.comp_sub_right _)).const_mul _
  nn x := mul_nonneg (coeff_nonneg _ _) (add_nonneg (h.nn _) (h.nn _))
  lip x y := by
    rw [nextW, nextW, mul_left_comm, mul_add (exp _)]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (coeff_nonneg _ _)
    · simpa using h.lip (x - t) (y - t)
    · simpa using h.lip (x - -t) (y - -t)
  shr s x := by
    refine le_of_eq_of_le ?_ (next_mono a t (h.shr s) x)
    unfold nextW
    rw [sub_right_comm x s t, sub_right_comm x s (-t), sub_right_comm x (-s) t,
      sub_right_comm x (-s) (-t)]
    ring

private lemma Shape.integral_next (h : Shape a f) (t) :
    ∫ x, nextW a t f x = exp (-((a * t) ^ 2 / 2)) * ∫ x, f x := by
  unfold nextW
  rw [integral_const_mul, integral_add (h.int.comp_sub_right _) (h.int.comp_sub_right _),
    integral_sub_right_eq_self, integral_sub_right_eq_self, coeff]
  ring

private lemma Shape.ft_next (h : Shape a f) (t s : ℝ)
    (hs : s * t = π / 2 ∨ angFT (fun x => (f x : ℂ)) s = 0) :
    angFT (fun x => (nextW a t f x : ℂ)) s = 0 := by
  let g : ℝ → ℂ := fun x => f x
  have hg : Integrable g := h.int.ofReal
  simp only [nextW, Complex.ofReal_add, Complex.ofReal_mul, angFT_const_mul]
  rw [angFT_add (hg.comp_sub_right _) (hg.comp_sub_right _), angFT_comp_sub_right,
    angFT_comp_sub_right, ← add_smul]
  rcases hs with hs | hs
  · rw [Complex.ofReal_neg, mul_neg, mul_assoc, ← Complex.ofReal_mul, hs]
    push_cast
    rw [mul_comm Complex.I, Complex.exp_pi_div_two_mul_I, Complex.exp_neg,
      Complex.exp_pi_div_two_mul_I, Complex.inv_I, add_neg_cancel, zero_smul, mul_zero]
  · change angFT g _ = _ at hs
    rw [hs, smul_zero, mul_zero]

private def stages (a : ℝ) (t : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun x => exp (-a * |x|)
  | n + 1 => nextW a (t n) (stages a t n)

private lemma make_aux (ha : 0 < a) (t : ℕ → ℝ) (ht : Summable fun n => t n ^ 2) :
    ∃ f : ℝ → ℝ, IsWindow a f ∧ ∀ n s, s * t n = π / 2 →
      angFT (fun x => (f x : ℂ)) s = 0 := by
  let u := stages a t
  let v := fun x => ⨅ n, u n x
  have hu (n) : Shape a (u n) := by
    induction n with
    | zero => exact shape_exp ha
    | succ n ih => exact ih.next (t n)
  have mono (x) : Antitone fun n => u n x :=
    antitone_nat_of_succ_le fun n => (hu n).shr (t n) x
  have tend (x) : Tendsto (fun n => u n x) atTop (𝓝 (v x)) :=
    tendsto_atTop_ciInf (mono x) ⟨0, by rintro _ ⟨n, rfl⟩; exact (hu n).nn x⟩
  have bound (n x) : ‖u n x‖ ≤ u 0 x := by
    rw [Real.norm_of_nonneg ((hu n).nn x)]
    exact mono x (Nat.zero_le n)
  have lip (x y) : exp (-a * |x - y|) * v x ≤ v y :=
    le_of_tendsto_of_tendsto' ((tend x).const_mul _) (tend y) fun n => (hu n).lip x y
  have ip : 0 < ∫ x, v x := by
    have lim : Tendsto (fun n => ∫ x, u n x) atTop (𝓝 (∫ x, v x)) :=
      tendsto_integral_of_dominated_convergence (u 0) (fun n => (hu n).int.1)
        (hu 0).int (fun n => ae_of_all _ (bound n)) (ae_of_all _ tend)
    let c := fun n => -((a * t n) ^ 2 / 2)
    have sum : Summable c := by
      simpa [c, mul_pow] using ((ht.mul_left (a ^ 2)).div_const 2).neg
    have eqn (n) : ∫ x, u n x = exp (∑ k ∈ Finset.range n, c k) * ∫ x, u 0 x := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, add_comm _ (c n), exp_add, mul_assoc, ← ih]
        exact (hu n).integral_next _
    rw [funext eqn] at lim
    rw [tendsto_nhds_unique lim (sum.hasSum.tendsto_sum_nat.rexp.mul_const _)]
    have ct : Continuous (u 0) := by change Continuous (fun x => exp (-a * |x|)); fun_prop
    exact mul_pos (exp_pos _) (integral_pos_of_integrable_nonneg_nonzero ct
      (hu 0).int (hu 0).nn (show u 0 0 ≠ 0 from (exp_pos _).ne'))
  let b := (∫ x, v x)⁻¹
  have bp : 0 < b := inv_pos.2 ip
  refine ⟨fun x => b * v x, ⟨?_, ?_, ⟨b, ?_⟩, ?_⟩, ?_⟩
  · intro x
    obtain ⟨y, hy⟩ : ∃ y, 0 < v y := by
      by_contra! h
      exact not_le_of_gt ip (integral_nonpos h)
    exact mul_pos bp (lt_of_lt_of_le (mul_pos (exp_pos _) hy) (lip y x))
  · intro x y
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (lip ..) bp.le
  · exact fun x => mul_le_mul_of_nonneg_left (le_of_tendsto' (tend x)
      (fun n => mono x (Nat.zero_le n))) bp.le
  · rw [integral_const_mul]; exact inv_mul_cancel₀ ip.ne'
  · intro n s hs
    have van (k) (hk : n + 1 ≤ k) : angFT (fun x => (u k x : ℂ)) s = 0 := by
      induction hk with
      | refl => exact (hu n).ft_next _ _ (.inl hs)
      | @step k _ ih => exact (hu k).ft_next _ _ (.inr ih)
    simp only [Complex.ofReal_mul, angFT_const_mul]
    refine mul_eq_zero_of_right _ (tendsto_nhds_unique ?_ (tendsto_const_nhds.congr'
      ((eventually_ge_atTop (n + 1)).mono fun k hk => (van k hk).symm)))
    unfold angFT laplace
    refine tendsto_integral_of_dominated_convergence (u 0) (fun k => ?_) (hu 0).int
      (fun k => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · have : AEStronglyMeasurable (fun x => (u k x : ℂ)) volume := (hu k).int.ofReal.1
      fun_prop
    · simpa [norm_smul, Complex.norm_exp] using bound k x
    · exact tendsto_const_nhds.smul (tend x).ofReal

/-- Window with exact Fourier zeros, at all nonzero entries of `s`. -/
public theorem exists_window (ha : 0 < a) {ι : Type*} [Countable ι] (s : ι → ℝ)
    (hs : Summable fun i => ((s i)⁻¹) ^ 2) :
    ∃ f : ℝ → ℝ, IsWindow a f ∧ ∀ i, s i ≠ 0 → angFT (fun x => (f x : ℂ)) (s i) = 0 := by
  obtain ⟨e⟩ : Nonempty (ι ⊕ ℕ ≃ ℕ) := by
    let := Encodable.ofCountable ι
    let := Denumerable.ofEncodableOfInfinite (ι ⊕ ℕ)
    exact ⟨Denumerable.eqv _⟩
  let t : ι ⊕ ℕ → ℝ := Sum.elim (fun i => π / 2 * (s i)⁻¹) (fun _ => 0)
  have ht : Summable (fun i => (t i) ^ 2) := by
    apply Summable.sum
    · simpa [t, Function.comp_def, mul_pow] using hs.mul_left ((π / 2) ^ 2)
    · simp [t, Function.comp_def]
  obtain ⟨f, hf, h⟩ := make_aux ha (fun n => t (e.symm n))
    ((e.symm.summable_iff (f := fun i => (t i) ^ 2)).2 ht)
  refine ⟨f, hf, fun i hi => h (e (.inl i)) (s i) ?_⟩
  rw [e.symm_apply_apply]
  change s i * (π / 2 * (s i)⁻¹) = _
  rw [mul_left_comm, mul_inv_cancel₀ hi, mul_one]

end OAI.NumberTheory.Langlands.FundamentalCurve

end

/-!
# Decay for clipped windows

Subtract the translate scaled by `exp (-a*h)`, still nonnegative
for one-sided cuts.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open MeasureTheory Real Set

private lemma edge_aux {a : ℝ} (ha : 0 ≤ a) {g : ℝ → ℝ}
    (hi : Integrable g) (hint : ∫ x, g x ≤ 1)
    (hl : ∀ x h, 0 ≤ h → exp (-a * h) * g (x - h) ≤ g x) (t : ℝ) :
    ‖angFT (fun x => (g x : ℂ)) t‖ * |t| ≤ π * a := by
  by_cases ht : t = 0
  · rw [ht, abs_zero, mul_zero]; positivity
  have hp := abs_pos.mpr ht
  let d := π / |t|
  have dp : 0 < d := by unfold d; positivity
  have ph : Complex.exp (Complex.I * t * d) = -1 := by
    rw [mul_assoc, ← Complex.ofReal_mul]
    have hd : |t| * d = π := mul_div_cancel₀ _ hp.ne'
    rcases lt_or_gt_of_ne ht with hn|hn
    · rw [abs_of_neg hn, neg_mul, neg_eq_iff_eq_neg] at hd
      rw [hd, Complex.ofReal_neg, mul_neg, Complex.exp_neg, mul_comm, Complex.exp_pi_mul_I,
        inv_neg_one]
    · rw [abs_of_pos hn] at hd
      rw [hd, mul_comm, Complex.exp_pi_mul_I]
  let c := exp (-a * d)
  have cp : 0 < c := exp_pos _
  have cl : 0 ≤ 1 - c := sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith))
  let G := fun x => (g x : ℂ)
  have hG : Integrable G := hi.ofReal
  have n (x) : ‖G x - c * G (x - d)‖ = g x - c * g (x - d) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (hl x d dp.le))]
  rw [← le_div_iff₀ hp, mul_comm π, mul_div_assoc]
  calc
    _ ≤ (1 + c) * ‖angFT G t‖ :=
      le_mul_of_one_le_left (norm_nonneg _) (by linarith)
    _ = ‖angFT (fun x => G x - c * G (x - d)) t‖ := by
      rw [angFT_sub hG ((hG.comp_sub_right d).const_mul _), angFT_const_mul,
        angFT_comp_sub_right G, ph, neg_smul, one_smul, mul_neg, sub_neg_eq_add,
        ← one_add_mul, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_add,
        Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ 1 + c)]
    _ ≤ _ := by
      apply (norm_angFT_le ..).trans
      simp only [n]
      rw [integral_sub hi ((hi.comp_sub_right d).const_mul _), integral_const_mul,
        integral_sub_right_eq_self, ← one_sub_mul]
      calc
        _ ≤ 1 - c := mul_le_of_le_one_right cl hint
        _ ≤ a * d := by unfold c; linarith [add_one_le_exp (-a * d)]

variable {a : ℝ} {f : ℝ → ℝ}

private lemma edge (ha : 0 ≤ a) (h : IsWindow a f) {s : Set ℝ}
    (hs : MeasurableSet s) (hu : IsUpperSet s) (t : ℝ) :
    ‖angFT (fun x => Complex.ofReal (s.indicator f x)) t‖ * |t| ≤ π * a := by
  have nn (x) : 0 ≤ s.indicator f x := indicator_nonneg (fun x _ => (h.pos x).le) x
  apply edge_aux ha (h.integrable.indicator hs)
  · rw [← h.integral]
    exact integral_mono (h.integrable.indicator hs) h.integrable fun x => by
      simp only [indicator]
      split
      · exact le_rfl
      · exact (h.pos x).le
  · intro x d hd
    by_cases hy : x - d ∈ s
    · rw [indicator_of_mem hy, indicator_of_mem (hu (sub_le_self x hd) hy)]
      simpa [abs_of_nonneg hd] using h.lip (x - d) x
    · rw [indicator_of_notMem hy, mul_zero]; exact nn x

public lemma IsWindow.decay (ha : 0 ≤ a) (h : IsWindow a f) (l r t : ℝ) :
    ‖angFT (fun x => Complex.ofReal ((Ioo l r).indicator f x)) t‖ * (1 + |t|) ≤
      1 + (π * a + π * a) := by
  let g := fun s : Set ℝ => fun x => Complex.ofReal (s.indicator f x)
  change ‖angFT (g (Ioo l r)) t‖ * _ ≤ _
  have hi (s) (hs : MeasurableSet s) : Integrable (g s) := (h.integrable.indicator hs).ofReal
  rw [mul_add, mul_one]
  apply add_le_add
  · apply (norm_angFT_le ..).trans
    rw [← h.integral]
    exact integral_mono (hi _ measurableSet_Ioo).norm h.integrable fun x => by
      simp only [g, indicator]
      split
      · rw [Complex.norm_real, Real.norm_of_nonneg (h.pos x).le]
      · simpa using (h.pos x).le
  · let S := Ioi l ∩ Ici r
    have he : g (Ioo l r) = fun x => g (Ioi l) x - g S x := by
      funext x
      simp only [S, g, indicator, mem_Ioo, mem_Ioi, mem_Ici, mem_inter_iff, ← not_lt]
      by_cases lx : l < x <;> by_cases xr : x < r <;> simp [lx, xr]
    have hm : MeasurableSet S := measurableSet_Ioi.inter measurableSet_Ici
    rw [he, angFT_sub (hi _ measurableSet_Ioi) (hi S hm)]
    apply le_trans (mul_le_mul_of_nonneg_right (norm_sub_le ..) (abs_nonneg _))
    rw [add_mul]
    exact add_le_add (edge ha h measurableSet_Ioi (isUpperSet_Ioi _) _)
      (edge ha h hm ((isUpperSet_Ioi _).inter (isUpperSet_Ici _)) _)

end OAI.NumberTheory.Langlands.FundamentalCurve
