module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Read.Boundary
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.RayWave

/-!
# The unadjusted real state kernel
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Read

open Set Filter Topology _root_.MeasureTheory
open scoped ENNReal

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
variable {G : Type} [Group G] [TopologicalSpace G]
variable [AtInfinity D]
open Real (exp)
variable (F : RealField D G) (c : ℝ → G)

private lemma raw_den (s r τ : ℝ) (l : kerTime D) (x y : G) :
    F.density (exp s) (exp r) x y (addr τ l) =
      min (exp s) (exp τ * exp r) * rawK F (s-r-τ) l x y := by
  have h : min (exp s) (exp τ * exp r) * max 1 (exp (s-r-τ)) = exp s := by
    rw [← Real.exp_add]
    rcases le_total s (τ+r) with le|le
    · rw [min_eq_left (Real.exp_le_exp.mpr le),
        max_eq_left (Real.exp_le_one_iff.mpr (by linarith)), mul_one]
    · rw [min_eq_right (Real.exp_le_exp.mpr le),
        max_eq_right (Real.one_le_exp (by linarith)), ← Real.exp_add]
      congr 1
      ring
  rw [rawK, ← mul_assoc, mul_right_comm (min ..), h, RealField.density,
    RealField.offset, Real.log_exp, Real.log_exp, addr, ← mul_assoc, ← shift_add,
    show r-s+τ = -(s-r-τ) by ring]
  rfl

private lemma raw_reverse (t : ℝ) (l : kerTime D) (x y : G) :
    rawK F t l x y = rawK F (-t) l⁻¹ y x := by
  have n : (F.n : ℝ) ≠ 0 := by exact_mod_cast F.pos.ne'
  unfold rawK RealField.tap
  rw [F.reversal x, time_addr, inv_addr, neg_neg, mul_pow,
    ← Real.exp_nat_mul, mul_div_cancel₀ t n, mul_inv, ← Real.exp_neg,
    mul_comm (exp (-t)), mul_assoc]
  rw [mul_max_of_nonneg _ _ (Real.exp_pos _).le, mul_one, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero, max_comm]

private lemma raw_near (l : kerTime D) {X : ℝ → G} {x : G}
    (tX : Tendsto X (𝓝[≠] 0) (𝓝 x)) (y : G) :
    Tendsto (fun t => ENNReal.ofReal (rawK F t l (X t) y)) (𝓝[≠] 0) (𝓝 (tie F l x y)) := by
  have id₀ : Tendsto (fun t => t) (𝓝[≠] 0) (𝓝 (0:ℝ)) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  have a : Tendsto (fun t => addr (-t) l) (𝓝[≠] 0) (𝓝 (l:D)) := by
    rw [← show addr (-0) l = (l:D) by simp]
    exact continuous_addr.continuousAt.tendsto.comp
      (id₀.neg.prodMk_nhds tendsto_const_nhds)
  have d : Tendsto (fun t => F.cost (X t) y (addr (-t) l)) (𝓝[≠] 0) (𝓝 (F.cost x y l)) :=
    F.continuous.continuousAt.tendsto.comp (tX.prodMk_nhds (tendsto_const_nhds.prodMk_nhds a))
  have first : Tendsto (fun t => ENNReal.ofReal (F.tap (X t) y (addr (-t) l)))
      (𝓝[≠] 0) (𝓝 (tie F l x y)) := by
    rw [tie, ← ENNReal.ofReal_pow (F.nonneg ..)]
    refine (ENNReal.tendsto_ofReal (d.pow F.n)).inv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ne : t ≠ 0)
    exact (ENNReal.ofReal_inv_of_pos
      (pow_pos (F.cost_pos _ _ (by simpa [off] using ne)) _)).symm
  have last : Tendsto (fun t : ℝ => ENNReal.ofReal (max 1 (exp t))) (𝓝[≠] 0) (𝓝 1) := by
    simpa only [Real.exp_zero, max_self, ENNReal.ofReal_one] using
      ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := 1)).max id₀.rexp)
  rw [← mul_one (tie ..)]
  refine (ENNReal.Tendsto.mul first (.inr (by simp)) last (.inl one_ne_zero)).congr ?_
  exact fun _ => (ENNReal.ofReal_mul (F.tap_nonneg ..)).symm

variable [IsTopologicalGroup G] [CompactSpace G]
variable {F c} {d : UDual G → ℝ} {E : Experiments D}

lemma HatResult.phase (h : HatResult F c d E) (z : c 0 = 1)
    {t : ℝ} (ne : t ≠ 0) (l x y) : hat F c t l x y = rawK F t l (c t * x) y := by
  have e := h.density t 0 0 (by simpa) l x y
  rw [raw_den, Real.log_exp, Real.log_exp, z, one_mul, one_mul, sub_zero, sub_zero] at e
  exact (mul_left_cancel₀ (by positivity) e).symm

lemma HatResult.raw (h : HatResult F c d E) (z : c 0 = 1) : RawResult F c where
  density s r τ _ := raw_den F s r τ
  phase := h.phase z
  positive ne l x y := by
    unfold rawK RealField.tap
    exact mul_pos (inv_pos.mpr (pow_pos (F.cost_pos _ _ (by simpa [off] using ne)) _))
      (lt_max_of_lt_left zero_lt_one)
  continuousOn := by
    rintro ⟨t,l,x,y⟩ (ne : t ≠ 0)
    unfold rawK
    refine ContinuousAt.continuousWithinAt (ContinuousAt.mul ?_ (by fun_prop))
    exact (F.continuous_tap x y (by simpa [off] using ne : addr (-t) l ∈ off)).tendsto.comp
      ((continuous_snd.snd.fst.prodMk (continuous_snd.snd.snd.prodMk
        (continuous_addr.comp (continuous_fst.neg.prodMk continuous_snd.fst)))).tendsto (t,l,x,y))
  gauge t l a x y := by simp only [rawK, RealField.tap, F.gauge]
  reverse := raw_reverse F
  near l _ y := raw_near F l tendsto_const_nhds y
  far ε pos := by
    obtain ⟨T,r⟩ := eventually_atTop.mp (Horizon.ray_far F c (half_pos pos))
    refine ⟨max 1 T, fun t ht l x y => ?_⟩
    obtain ⟨p, q⟩ := max_le_iff.mp ht
    have ne : t ≠ 0 := abs_pos.mp (zero_lt_one.trans_le p)
    rw [← mul_inv_cancel_left (c t) x, ← h.phase z ne]
    exact (r _ q _ _).trans_lt (half_lt_self pos)

lemma HatResult.boundary_limit (h : HatResult F c d E) (z : c 0 = 1) (cc : Continuous c)
    (l x y) : Tendsto (fun t => weighted F c t l x y) (𝓝[>] 0) (𝓝 (tie F l x y)) := by
  have p : Tendsto (fun t => c t * x) (𝓝[≠] 0) (𝓝 x) := by
    simpa only [z,one_mul] using tendsto_nhdsWithin_of_tendsto_nhds
      (s := ({0}ᶜ : Set ℝ)) ((cc.tendsto 0).mul_const x)
  have L := raw_near F l p y
  have W : Tendsto (fun t : ℝ => ENNReal.ofReal (exp (-t/2))) (𝓝[≠] 0) (𝓝 1) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    have c' : Continuous (fun t : ℝ => ENNReal.ofReal (exp (-t/2))) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    simpa using c'.tendsto 0
  apply tendsto_nhdsWithin_mono_left (show Ioi (0:ℝ) ⊆ {0}ᶜ from fun _ ht => ne_of_gt ht)
  rw [← one_mul (tie ..)]
  refine (ENNReal.Tendsto.mul W (.inl one_ne_zero) L (.inr (by simp))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ne : t ≠ 0)
  rw [weighted, h.phase z ne, ENNReal.ofReal_mul (Real.exp_pos _).le]

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Read
