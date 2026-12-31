module

public import OAI.NumberTheory.Langlands.UFrame.SpotSpace
public import OAI.NumberTheory.Langlands.UFrame.SpotMean
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Spot derivatives

Concavity and differentiability hypotheses on radial increments at every spot.
We can represent derivatives jointly at phase-space level and pass them under the mean.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.UFrame

open MeasureTheory Filter
open scoped Topology NNReal

variable {I : Type*} {U : UFrame I}
variable {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}

open scoped InnerProductSpace RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Representative rates. -/
structure Rates (U : UFrame I) (μ : ∀ i, Measure (Ω i))
    (f : E → ∀ i, Ω i → ℝ) (R : ∀ i, Ω i → E) : Prop where
  tame : ∀ x, U.Tame μ (f x)
  rates : U.Tame μ R
  concave : ∀ (w : U.Spot μ) (x : E), ConcaveOn ℝ Set.univ (fun t : ℝ => w.eval (f (t • x)))
  deriv : ∀ (w : U.Spot μ) (x : E), HasDerivAt (fun t : ℝ => w.eval (f (t • x))) ⟪w.eval R, x⟫ 0

variable {f : E → ∀ i, Ω i → ℝ} {R : ∀ i, Ω i → E}

theorem Rates.slide (h : U.Rates μ f R) {Ω' : I → Type*} [∀ i, MeasurableSpace (Ω' i)]
    {ν : ∀ i, Measure (Ω' i)} {r : ∀ i, Ω' i → Ω i}
    (hr : U.Slide ν μ r) :
    U.Rates ν (fun x i y => f x i (r i y)) (fun i y => R i (r i y)) where
  tame x := (h.tame x).slide hr
  rates := h.rates.slide hr
  concave w x := by simp_rw [hr.eval]; exact h.concave ..
  deriv w x := by simp_rw [hr.eval]; exact h.deriv ..

private theorem exists_slope_rep {g : ℝ → ∀ i, Ω i → ℝ} {d : U.Spot μ → ℝ}
    (hg : ∀ t, U.Tame μ (g t))
    (hc : ∀ w : U.Spot μ, ConcaveOn ℝ Set.univ (fun t => w.eval (g t)))
    (hd : ∀ w : U.Spot μ, HasDerivAt (fun t => w.eval (g t)) (d w) 0) :
    ∃ r, U.Tame μ r ∧ ∀ w : U.Spot μ, w.eval r = d w := by
  let s t i y := (g t i y - g 0 i y) * t⁻¹
  have hs (t) : U.Tame μ (s t) := ((hg t).sub (hg 0)).mul (Tame.const _)
  have he (w : U.Spot μ) (t) : w.eval (s t) = slope (fun t => w.eval (g t)) 0 t := by
    rw [slope_def_field, sub_zero, div_eq_mul_inv]
    exact w.eval_eq (((hg t).tendsto w).sub ((hg 0).tendsto w) |>.mul_const _)
  let q (n : ℕ) := 1 / (n + (1 : ℝ))
  have hq (n) : 0 < q n := by dsimp [q]; positivity
  have cmp (w : U.Spot μ) (n j : ℕ) : w.eval (s (q n)) ≤ w.eval (s (-q j)) := by
    rw [he, he]
    exact (hc w).slope_anti (Set.mem_univ _) ⟨trivial, (neg_neg_of_pos (hq j)).ne⟩
      ⟨trivial, (hq n).ne'⟩ ((neg_neg_of_pos (hq j)).trans (hq n)).le
  obtain ⟨r, hr, h⟩ := Tame.interpolate (fun n => hs (q n)) (fun n => hs (-q n)) cmp
  refine ⟨r, hr, fun w => ?_⟩
  have hp : Tendsto q atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hn : Tendsto (fun n => -q n) atTop (𝓝 0) := by simpa using hp.neg
  have dp := (hd w).tendsto_slope.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hp, Eventually.of_forall fun n => (hq n).ne'⟩)
  have dn := (hd w).tendsto_slope.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hn, Eventually.of_forall fun n => (neg_neg_of_pos (hq n)).ne⟩)
  simp_rw [he] at h
  exact le_antisymm
    (ge_of_tendsto dn (Eventually.of_forall fun n => (h w n).2))
    (le_of_tendsto dp (Eventually.of_forall fun n => (h w n).1))

theorem exists_rates [FiniteDimensional ℝ E]
    (hf : ∀ x, U.Tame μ (f x))
    (hc : ∀ w : U.Spot μ, ∀ x : E, ConcaveOn ℝ Set.univ (fun t : ℝ => w.eval (f (t • x))))
    (d : U.Spot μ → E)
    (hd : ∀ w : U.Spot μ, ∀ x : E, HasDerivAt (fun t : ℝ => w.eval (f (t • x))) ⟪d w, x⟫ 0) :
    ∃ R, U.Rates μ f R ∧ ∀ w : U.Spot μ, w.eval R = d w := by
  let b := stdOrthonormalBasis ℝ E
  choose r hr he using fun j => exists_slope_rep (fun t => hf (t • b j))
    (fun w => hc w _) (fun w => hd w _)
  let R i y := ∑ j, r j i y • b j
  have h (w : U.Spot μ) : w.eval R = d w := by
    apply w.eval_eq
    rw [← b.sum_repr (d w)]
    apply tendsto_finsetSum
    intro j _
    rw [b.repr_apply_apply, real_inner_comm, ← he]
    exact ((hr j).tendsto w).smul tendsto_const_nhds
  refine ⟨R, ⟨hf, ?_, hc, ?_⟩, h⟩
  · exact Tame.sum Finset.univ fun j _ => (hr j).smul (Tame.const _)
  · intro w x
    rw [h]; exact hd w x

theorem Rates.uniform (h : U.Rates μ f R) (x : E) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ w : U.Spot μ,
      |slope (fun r : ℝ => w.eval (f (r • x))) 0 t - ⟪w.eval R, x⟫| < ε := by
  let d (w : U.Spot μ) := ⟪w.eval R, x⟫
  let g (w : U.Spot μ) := slope (fun r : ℝ => w.eval (f (r • x))) 0
  have c (t : ℝ) : Continuous (fun w => g w t - d w) := by
    simp only [g, d, slope_def_field]
    exact (((h.tame _).continuous.sub (h.tame _).continuous).div_const _).sub
      (h.rates.continuous.inner continuous_const)
  let P (s : Set (U.Spot μ)) :=
    ∀ᶠ t in 𝓝[≠] 0, ∀ w ∈ s, |g w t - d w| < ε
  suffices P Set.univ by simpa [P, g, d] using this
  apply isCompact_univ.induction_on (p := P)
  · simp [P]
  · exact fun _ _ hs ht => ht.mono fun _ h₁ w hw => h₁ w (hs hw)
  · intro _ _ hs ht
    filter_upwards [hs, ht] with _ h₁ h₂
    rintro w (hw | hw)
    · exact h₁ w hw
    · exact h₂ w hw
  intro w _
  have hlim : ∀ᶠ t in 𝓝[≠] (0 : ℝ), g w t - d w ∈ Set.Ioo (-ε) ε := by
    apply ((h.deriv w x).tendsto_slope.sub_const (d w)).eventually
    exact Ioo_mem_nhds (by simpa [d]) (by simpa [d])
  obtain ⟨a, ha, ha'⟩ := (((hlim.filter_mono (nhdsLT_le_nhdsNE _)).and
    self_mem_nhdsWithin)).exists
  obtain ⟨b, hb, hb'⟩ := (((hlim.filter_mono (nhdsGT_le_nhdsNE _)).and
    self_mem_nhdsWithin)).exists
  change a < 0 at ha'; change 0 < b at hb'
  rw [nhdsWithin_univ]
  refine ⟨{v | g v a - d v < ε ∧ -ε < g v b - d v},
    ((c a).continuousAt.eventually (gt_mem_nhds ha.2)).and
      ((c b).continuousAt.eventually (lt_mem_nhds hb.1)), ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ha' hb'), self_mem_nhdsWithin]
    with t ht ht'
  intro v hv
  have hh : AntitoneOn (g v) (Set.univ \ {0}) :=
    (h.concave v x).slope_anti (Set.mem_univ _)
  rw [abs_lt]
  exact ⟨hv.2.trans_le (sub_le_sub_right
    (hh ⟨trivial, ht'⟩ ⟨trivial, hb'.ne'⟩ ht.2.le) _), (sub_le_sub_right
    (hh ⟨trivial, ha'.ne⟩ ⟨trivial, ht'⟩ ht.1.le) _).trans_lt hv.1⟩

theorem Rates.weighted (h : U.Rates μ f R) (hm : U.Thick μ)
    {p : ∀ i, Ω i → ℝ} (hp : U.Tame μ p) (x : E) :
    HasDerivAt (fun t : ℝ => U.mean μ (fun i y => p i y * f (t • x) i y))
      (U.mean μ (fun i y => p i y * ⟪R i y, x⟫)) 0 := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  let c := U.mean μ (fun i y => |p i y|)
  have hd : ∃ d > 0, d * c < ε := by
    have : ∀ᶠ d in 𝓝[>] (0:ℝ), d * c < ε :=
      (continuous_id'.mul continuous_const).continuousWithinAt.eventually
        (gt_mem_nhds (by simpa using hε))
    exact (Eventually.and (show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin) this).exists
  obtain ⟨d, hd, he⟩ := hd
  filter_upwards [h.uniform x hd] with t ht
  let a (s : ℝ) i y := p i y * f (s • x) i y
  let b i y := p i y * ⟪R i y, x⟫
  let e i y := (t⁻¹ • (a t i y - a 0 i y)) - b i y
  have ha (s) : U.Tame μ (a s) := hp.mul (h.tame _)
  have hb : U.Tame μ b := hp.mul (h.rates.comp (continuous_id'.inner continuous_const))
  have hp' : U.Tame μ (fun i y => |p i y|) := hp.comp continuous_abs
  have hos (w : U.Spot μ) : |w.eval e| ≤ d * |w.eval p| := by
    let f₀ (s : ℝ) := w.eval (f (s • x))
    have ha' (s) : Tendsto (fun z : Sigma Ω => a s z.1 z.2) w.f (𝓝 (w.eval p * f₀ s)) :=
      (hp.tendsto w).mul ((h.tame _).tendsto w)
    have hb' : Tendsto (fun z : Sigma Ω => b z.1 z.2) w.f
        (𝓝 (w.eval p * ⟪w.eval R, x⟫)) :=
      (hp.tendsto w).mul ((h.rates.tendsto w).inner tendsto_const_nhds)
    have heq : w.eval e = (slope f₀ 0 t - ⟪w.eval R, x⟫) * w.eval p := by
      rw [w.eval_eq ((tendsto_const_nhds.smul ((ha' t).sub (ha' 0))).sub hb'),
        slope_def_field, smul_eq_mul, sub_zero, div_eq_mul_inv]
      ring
    rw [heq, abs_mul]
    exact mul_le_mul_of_nonneg_right (ht w).le (abs_nonneg _)
  change dist (slope (fun t => U.mean μ (a t)) 0 t) (U.mean μ b) < ε
  have hg := (Tame.const t⁻¹).smul ((ha t).sub (ha 0))
  rw [Real.dist_eq, slope_def_field, sub_zero, div_eq_inv_mul,
    ← (ha t).mean_sub (ha 0) hm, ← smul_eq_mul,
    ← ((ha t).sub (ha 0)).mean_smul hm, ← hg.mean_sub hb hm]
  change |U.mean μ e| < ε
  apply lt_of_le_of_lt _ he
  rw [abs_le]
  have he' : U.Tame μ e := hg.sub hb
  have hp'' (w : U.Spot μ) (r : ℝ) :
      w.eval (fun i y => r • |p i y|) = r * |w.eval p| :=
    w.eval_eq (tendsto_const_nhds.mul (hp.tendsto w).abs)
  dsimp only [c]
  constructor
  · rw [← neg_mul, ← smul_eq_mul, ← hp'.mean_smul hm]
    refine ((Tame.const _).smul hp').mean_mono he' hm fun w => ?_
    rw [hp'', neg_mul]
    exact (abs_le.mp (hos w)).1
  · rw [← smul_eq_mul, ← hp'.mean_smul hm]
    refine he'.mean_mono ((Tame.const _).smul hp') hm fun w => ?_
    rw [hp'']
    exact (abs_le.mp (hos w)).2

theorem Rates.mean (h : U.Rates μ f R) (hm : U.Thick μ) (x : E) :
    HasDerivAt (fun t : ℝ => U.mean μ (f (t • x)))
      (U.mean μ (fun i y => ⟪R i y, x⟫)) 0 := by
  simpa only [one_mul] using h.weighted hm (Tame.const 1) x

end OAI.NumberTheory.Langlands.UFrame
