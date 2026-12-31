module

public import OAI.NumberTheory.Langlands.PrimeHorizon.Horizon
public import OAI.NumberTheory.Langlands.PicardTrace
public import OAI.NumberTheory.Langlands.PicardLoc
public import OAI.NumberTheory.Langlands.HeckeUnitary

/-!
# More on recognition

After construction of the Picard homomorphisms, recover a strengthened
form of the realization criterion. In particular no diffuseness required.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff
namespace OAI.NumberTheory.Langlands

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [PrimeHorizon K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}

/-- Translates of the discrepancy measure restricted to a set of places
have bounded mass on compact time windows. -/
def BoundedWindows (S : Set (FinPlace F)) (e : FinPlace F → ℝ) : Prop :=
  ∀ W : Set ℝ, IsCompact W → ∃ C : ℝ, ∀ᶠ t in atTop,
    ∀ s : Finset S, (∀ v ∈ s, Real.log v.val.q - t ∈ W) →
      ∑ v ∈ s, e v * (Real.log v.val.q / Real.sqrt v.val.q) ≤ C

private theorem window_limit {S : Set (FinPlace F)} {e : FinPlace F → ℝ}
    (bw : BoundedWindows S e)
    {W : Set ℝ} (hw : IsCompact W)
    {l : Filter ℝ} (hl : l ≤ atTop) (g : ℝ → S → ℂ)
    (hwnd : ∀ t v, g t v ≠ 0 → Real.log v.val.q - t ∈ W)
    (hg : ∀ᶠ t in l, ∀ v, ‖g t v‖ ≤ e v) :
    Tendsto (fun t => ∑' v : S, (Real.log v.val.q / v.val.q) • g t v)
      l (𝓝 0) := by
  classical
  obtain ⟨C,hc⟩ := bw W hw
  obtain ⟨a,ha⟩ := hw.bddBelow
  let wt t := (Real.sqrt (Real.exp (a+t)))⁻¹
  have ht : Tendsto (fun t => wt t * max C 0) l (𝓝 0) := by
    have h : Tendsto (fun t => Real.exp (a+t)) l atTop :=
      Real.tendsto_exp_atTop.comp ((tendsto_atTop_add_const_left _ a tendsto_id).mono_left hl)
    have h' : Tendsto wt l (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h)
    simpa using h'.mul_const (max C 0)
  apply squeeze_zero_norm' _ ht
  filter_upwards [hc.filter_mono hl, hg] with t hc hg
  have hwt : 0 ≤ wt t := by unfold wt; positivity
  by_cases hs : Summable (fun v : S => (Real.log v.val.q / v.val.q) • g t v)
  · refine le_of_tendsto' hs.hasSum.norm ?_
    intro s
    let u := s.filter (fun v => g t v ≠ 0)
    have hu : ∀ v ∈ u, Real.log v.val.q - t ∈ W :=
      fun v hv => hwnd _ _ (Finset.mem_filter.mp hv).2
    rw [← Finset.sum_subset (show u ⊆ s from Finset.filter_subset ..) ?_]
    · refine (norm_sum_le ..).trans (le_trans ?_
        (mul_le_mul_of_nonneg_left ((hc u hu).trans (le_max_left ..)) hwt))
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro v hv
      have hq : (1:ℝ) < v.val.q := by exact_mod_cast v.val.one_lt_q
      have hq' : (0:ℝ) < v.val.q := one_pos.trans hq
      have hlg := Real.log_pos hq
      have hqw : (Real.sqrt v.val.q)⁻¹ ≤ wt t :=
        inv_anti₀ (by positivity) (Real.sqrt_le_sqrt
          ((Real.le_log_iff_exp_le hq').mp (le_sub_iff_add_le.mp (ha (hu _ hv)))))
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hlg.le hq'.le)]
      calc
        _ = (Real.sqrt v.val.q)⁻¹ * (‖g t v‖ * (Real.log v.val.q / Real.sqrt v.val.q)) := by
          field_simp; rw [Real.sq_sqrt hq'.le,mul_comm]
        _ ≤ _ := by gcongr; exact hg v
    · intro v hv hn
      have hzero : g t v = 0 := not_ne_iff.mp (fun h => hn (Finset.mem_filter.mpr ⟨hv,h⟩))
      rw [hzero,smul_zero]
  · rw [tsum_eq_zero_of_not_summable hs, norm_zero]
    positivity

private theorem cir_dist (a b c : Circle) : dist (a*b) (a*c) = dist b c := by
  change dist (_ * _ : ℂ) (_ * _) = dist (_ : ℂ) _
  rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, Circle.norm_coe, one_mul]

theorem eq_one_of_near_frobs
    (d : ZF K ι →ₜ* Circle) {S : Set (FinPlace F)} {e : FinPlace F → ℝ}
    (hS : S ∈ degreeOne F) (bw : BoundedWindows S e)
    (h : ∀ v ∈ S, ∀ z ∈ frobs K ι v, dist (d z) 1 ≤ e v) (z) :
    d z = 1 := by
  let sh (t : ℝ) : ZF K ι := (Multiplicative.ofAdd (-t),1)
  obtain ⟨c,hc⟩ := exists_clusterPt_of_compactSpace (map (fun t => d (sh t)) atTop)
  obtain ⟨l,hl,ht⟩ := mapClusterPt_iff_ultrafilter.1 hc
  suffices ha : ∀ x, d x = c by rw [ha z, ← ha 1, map_one]
  intro x
  by_contra hx
  obtain ⟨r,hr,hr'⟩ := exists_between (dist_pos.mpr hx)
  let t (y : ZF K ι) := y.1.toAdd
  obtain ⟨b,hb,-,kc,hbi⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := t x)) isClosed_empty (disjoint_empty _)
  let f (y : ZF K ι) := b (t y) * max (dist (d y) c - r) 0
  have hf (y) : 0 ≤ f y := mul_nonneg (hbi _).1 (le_max_right ..)
  have hfc : Continuous f := by unfold f t; fun_prop
  have hsupp {y} (hy : f y ≠ 0) : t y ∈ tsupport b :=
    subset_tsupport _ (left_ne_zero_of_mul hy)
  have hfk : HasCompactSupport f := by
    let W := Multiplicative.ofAdd '' tsupport b
    have hW : IsCompact W := kc.image (by fun_prop)
    have hw := hW.prod (isCompact_univ (X := KF K ι))
    exact hw.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun y hy => ⟨⟨_,hsupp hy,rfl⟩,trivial⟩) hw.isClosed)
  have hfx : f x ≠ 0 := by
    unfold f
    rw [show b (t x) = 1 from hb (mem_singleton _), one_mul]
    exact (lt_of_lt_of_le (sub_pos.mpr hr') (le_max_left ..)).ne'
  have hh : (∫ y, (f y : ℂ) ∂TimeGroup.kappa _) ≠ 0 := by
    rw [integral_complex_ofReal, Ne, Complex.ofReal_eq_zero]
    exact (integral_pos_of_integrable_nonneg_nonzero hfc
      (hfc.integrable_of_hasCompactSupport hfk) hf hfx).ne'
  choose p hp using fun v => nonempty_frobs K ι v
  have he : ∀ x y, (f (x*y*x⁻¹) : ℂ) = f y := by
    intro x y
    have e : t (x*y*x⁻¹) = t y := by simp [t]
    unfold f; rw [e,map_mul,map_mul,map_inv,mul_comm (d x),mul_inv_cancel_right]
  apply hh
  refine tendsto_nhds_unique ((PrimeHorizon.tendsto ι hS p (fun v _ => hp v)
    (fun y => (f y : ℂ)) (Complex.continuous_ofReal.comp hfc) (hfk.comp_left Complex.ofReal_zero) he).mono_left hl)
    (window_limit bw kc hl (fun u v => f (sh u * p v.val)) ?_ ?_)
  · intro u v huv
    have hi := hsupp (y := sh u * p v) (by exact_mod_cast huv)
    simpa [t,sh,(hp v).1,sub_eq_add_neg,add_comm] using hi
  · filter_upwards [ht.eventually (Metric.ball_mem_nhds c hr)] with u hu v
    rw [Complex.norm_real, Real.norm_of_nonneg (hf _)]
    refine le_trans ?_ (h v v.property _ (hp v))
    unfold f
    apply le_trans (mul_le_of_le_one_left (le_max_right ..) (hbi _).2)
    refine max_le (sub_le_iff_le_add.mpr ?_) dist_nonneg
    rw [map_mul]
    rw [← cir_dist (d (sh u)) _ 1]
    rw [mul_one]
    exact (dist_triangle _ _ _).trans (add_le_add le_rfl (Metric.mem_ball.mp hu).le)

open FundamentalCurve GlobalLanglandsGroup
variable [StabProjection K] [HasPicard K] [PicardLoc K] [Wave K] [PicardTrace K]

theorem picard_realize (η : IdeleClass F →ₜ* Circle) (l : ZF K ι →ₜ* Circle)
    {S : Set (FinPlace F)} {e : FinPlace F → ℝ}
    (hS : S ∈ degreeOne F) (bw : BoundedWindows S e)
    (h : ∀ v ∈ S, ∀ P : Prolong K ι v, ∀ z : P.D, (P.time z).toAdd = Real.log v.q →
      dist (l z.val) (η (P.locClass z)) ≤ e v) :
    l = η.comp (picard K ι) ∧ PicardRealizes η l ∧
    ∀ g : ℝ → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g →
      Wave.Lsub (KF K ι) (fun z => g z.1.toAdd * (l z : ℂ)) =
        (HeckeChar.euler (PontryaginDual.toUnits η)).trace g := by
  have hl : l = η.comp (picard K ι) := by
    ext1 z
    apply div_eq_one.mp
    refine eq_one_of_near_frobs (l / η.comp (picard K ι)) hS bw ?_ z
    intro v hv x hx
    obtain ⟨P,hp⟩ := exists_prolong_of_mem_placeSlice hx
    let y : P.D := ⟨x,hp⟩
    change dist (l y.val / η (picard K ι y.val)) 1 ≤ _
    rw [← cir_dist (η (picard K ι y.val)), mul_one, mul_div_cancel, P.picard_apply]
    exact h v hv P y hx.1
  subst l
  refine ⟨rfl, (PicardLoc.isPicardMap ι).comp _, ?_⟩
  intro g hg hc
  exact PicardTrace.trace ι _ (PontryaginDual.isUnitary_toUnits η) hg hc

end OAI.NumberTheory.Langlands
