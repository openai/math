module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Prod

namespace OAI

/-!
# Sampling a pair of radial strips

A Fubini lemma for a small continuous density on the product of a positive
interval with a compact torus (here any compact additive group). Find a
basepoint with small density, small loop integrals and small strip integrals.
-/

@[expose] public section
noncomputable section

namespace Yamabe.Localization.Holonomy.Transfer

open MeasureTheory Set Filter

theorem continuousOn_integral_strip {X : Type} [TopologicalSpace X]
    [FirstCountableTopology X] {s : Set X} (hs : IsCompact s)
    {a b : ℝ} {f : X × ℝ → ℝ}
    (hf : ContinuousOn f (s ×ˢ Icc a b)) :
    ContinuousOn (fun x => ∫ t in Icc a b, f (x, t)) s := by
  obtain ⟨C, hC⟩ := (hs.prod isCompact_Icc).exists_bound_of_continuousOn hf
  refine continuousOn_of_dominated ?_ ?_ (integrable_const C) ?_
  · intro x hx
    have hc : ContinuousOn (fun t => f (x, t)) (Icc a b) :=
      hf.comp (continuousOn_const.prodMk continuousOn_id) fun _ ht => ⟨hx, ht⟩
    exact hc.aestronglyMeasurable measurableSet_Icc
  · intro x hx
    exact (ae_restrict_mem measurableSet_Icc).mono fun t ht => hC _ ⟨hx, ht⟩
  · refine (ae_restrict_mem measurableSet_Icc).mono fun t ht => ?_
    exact hf.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx => ⟨hx, ht⟩

private theorem exists_radius {a b : ℝ} (ha : 0 < a) (hab : a ≤ b / 2)
    {f : ℝ → ℝ} (hf : IntegrableOn f (Icc a b))
    (hn : ∀ r ∈ Icc a b, 0 ≤ f r) :
    ∃ r ∈ Ioo (b / 2) b, r * f r ≤ 2 * ∫ s in Icc a b, f s := by
  have hb : 0 < b := by linarith
  have hlen : 0 < b - b / 2 := by linarith
  have sub : Ioo (b / 2) b ⊆ Icc a b := fun _ h => ⟨hab.trans h.1.le, h.2.le⟩
  obtain ⟨r, hr, le⟩ := exists_le_setAverage (by rw [Real.volume_Ioo]; positivity)
    (by simp) (hf.mono_set sub)
  rw [setAverage_eq, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith)] at le
  refine ⟨r, hr, ?_⟩
  calc
    _ ≤ b * f r := mul_le_mul_of_nonneg_right hr.2.le (hn _ (sub hr))
    _ ≤ b * ((b - b / 2)⁻¹ * ∫ s in Ioo (b / 2) b, f s) :=
      mul_le_mul_of_nonneg_left le hb.le
    _ ≤ _ := by
      rw [← mul_assoc, show b * (b - b / 2)⁻¹ = 2 by
        rw [← div_eq_mul_inv, div_eq_iff hlen.ne']; ring]
      exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hf
        ((ae_restrict_mem measurableSet_Icc).mono hn) (Eventually.of_forall sub)) (by norm_num)

variable {G : Type}

def loopAvg [Add G] (f : ℝ × G → ℝ) (e : ℝ → G) (x : ℝ × G) :=
  ∫ t in Icc (0 : ℝ) 1, f (x.1, x.2 + e t)

variable [AddGroup G] [TopologicalSpace G] [ContinuousAdd G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
  {a b : ℝ} {f : ℝ × G → ℝ} {e : ℝ → G}

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private theorem continuousOn_pair (hf : ContinuousOn f (Icc a b ×ˢ univ))
    (he : Continuous e) :
    ContinuousOn (fun p : (ℝ × G) × ℝ => f (p.1.1, p.1.2 + e p.2))
      ((Icc a b ×ˢ univ) ×ˢ Icc (0 : ℝ) 1) :=
  hf.comp (continuousOn_fst.fst.prodMk
    (continuousOn_fst.snd.add (he.comp_continuousOn continuousOn_snd)))
    fun _ h => ⟨h.1.1, trivial⟩

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem continuousOn_loopAvg (hf : ContinuousOn f (Icc a b ×ˢ univ))
    (he : Continuous e) :
    ContinuousOn (loopAvg f e) (Icc a b ×ˢ univ) :=
  continuousOn_integral_strip (isCompact_Icc.prod isCompact_univ) (continuousOn_pair hf he)

private theorem integral_loopAvg_slice (hf : ContinuousOn f (Icc a b ×ˢ univ))
    (he : Continuous e) {r : ℝ} (hr : r ∈ Icc a b) :
    (∫ y, loopAvg f e (r, y) ∂μ) = ∫ y, f (r, y) ∂μ := by
  have hc : ContinuousOn (fun z : G × ℝ => f (r, z.1 + e z.2))
      (univ ×ˢ Icc (0 : ℝ) 1) :=
    (continuousOn_pair hf he).comp
      ((continuousOn_const.prodMk continuousOn_fst).prodMk continuousOn_snd)
      fun _ h => ⟨⟨hr, trivial⟩, h.2⟩
  change (∫ y, ∫ t in Icc (0 : ℝ) 1, f (r, y + e t) ∂volume ∂μ) = _
  rw [integral_integral_swap]
  · have h (t : ℝ) : (∫ y, f (r, y + e t) ∂μ) = ∫ y, f (r, y) ∂μ :=
      integral_add_right_eq_self (fun y => f (r, y)) _
    simp_rw [h]
    simp
  · rw [← Measure.restrict_univ (μ := μ), Measure.prod_restrict]
    exact hc.integrableOn_compact (isCompact_univ.prod isCompact_Icc)

omit [AddGroup G] [ContinuousAdd G] [μ.IsAddRightInvariant] in
private theorem int (hf : ContinuousOn f (Icc a b ×ˢ univ)) :
    IntegrableOn f (Icc a b ×ˢ univ) (volume.prod μ) :=
  hf.integrableOn_compact (isCompact_Icc.prod isCompact_univ)

private theorem integral_loopAvg (hf : ContinuousOn f (Icc a b ×ˢ univ))
    (he : Continuous e) :
    (∫ x in (Icc a b ×ˢ univ), loopAvg f e x ∂(volume.prod μ)) =
      ∫ x in (Icc a b ×ˢ univ), f x ∂(volume.prod μ) := by
  rw [setIntegral_prod _ (int μ (continuousOn_loopAvg hf he)),
      setIntegral_prod _ (int μ hf), Measure.restrict_univ]
  exact setIntegral_congr_fun measurableSet_Icc fun _ => integral_loopAvg_slice μ hf he

omit [AddGroup G] [ContinuousAdd G] [μ.IsAddRightInvariant] in
private theorem exists_angle (hf : ContinuousOn f (Icc a b ×ˢ univ)) :
    ∃ y, (∫ r in Icc a b, f (r, y)) ≤
      ∫ x in (Icc a b ×ˢ univ), f x ∂(volume.prod μ) := by
  have hi : Integrable f ((volume.restrict (Icc a b)).prod μ) := by
    rw [← Measure.restrict_univ (μ := μ), Measure.prod_restrict]
    exact int μ hf
  rw [← Measure.prod_restrict, Measure.restrict_univ, integral_prod_symm _ hi]
  exact exists_le_integral hi.integral_prod_right

omit [AddGroup G] [ContinuousAdd G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] in
theorem int_line (hf : ContinuousOn f (Icc a b ×ˢ univ)) (y : G) :
    IntegrableOn (fun s => f (s, y)) (Icc a b) :=
  (hf.comp (continuousOn_id.prodMk continuousOn_const) (fun _ h => ⟨h, trivial⟩))
    |>.integrableOn_compact isCompact_Icc

/-- Simultaneously sample the density, the loop integrals at that basepoint
and the full strip integrals for the same loops. -/
theorem sample (ha : 0 < a) (hab : a ≤ b / 2)
    (hf : ContinuousOn f (Icc a b ×ˢ univ))
    (hn : ∀ x ∈ Icc a b ×ˢ univ, 0 ≤ f x)
    {E : ℝ} (hE : (∫ x in (Icc a b ×ˢ univ), f x ∂(volume.prod μ)) ≤ E)
    {e₁ e₂ : ℝ → G} (h₁ : Continuous e₁) (h₂ : Continuous e₂) :
    ∃ (y : G) (r : ℝ), r ∈ Ioo (b / 2) b ∧
      r * f (r, y) ≤ 6 * E ∧
      ∀ e ∈ ({e₁, e₂} : Set (ℝ → G)),
        r * loopAvg f e (r, y) ≤ 6 * E ∧
        (∫ s in Icc a b, loopAvg f e (s, y)) ≤ 3 * E := by
  let F x := f x + loopAvg f e₁ x + loopAvg f e₂ x
  have c₁ := continuousOn_loopAvg hf h₁
  have c₂ := continuousOn_loopAvg hf h₂
  have hc : ContinuousOn F _ := (hf.add c₁).add c₂
  obtain ⟨y, hy⟩ := exists_angle μ hc
  have hI : (∫ r in Icc a b, F (r, y)) ≤ 3 * E := by
    apply hy.trans
    dsimp only [F]
    rw [integral_add (int μ (show ContinuousOn (fun x => f x + loopAvg f e₁ x) _ from hf.add c₁)) (int μ c₂),
        integral_add (int μ hf) (int μ c₁),
        integral_loopAvg μ hf h₁, integral_loopAvg μ hf h₂]
    linarith
  have nloop {s} (hs : s ∈ Icc a b) (e : ℝ → G) :
      0 ≤ loopAvg f e (s, y) :=
    setIntegral_nonneg measurableSet_Icc fun _ _ => hn _ ⟨hs, trivial⟩
  have le {s} (hs : s ∈ Icc a b) : f (s, y) ≤ F (s, y) :=
    (le_add_of_nonneg_right (nloop hs e₁)).trans (le_add_of_nonneg_right (nloop hs e₂))
  obtain ⟨r, hr, h⟩ := exists_radius ha hab (int_line hc y)
    (fun _ hs => (hn _ ⟨hs, trivial⟩).trans (le hs))
  have hr' : r ∈ Icc a b := ⟨hab.trans hr.1.le, hr.2.le⟩
  have hr0 := ha.le.trans hr'.1
  have h' : r * F (r, y) ≤ 6 * E := h.trans (by linarith)
  refine ⟨y, r, hr, (mul_le_mul_of_nonneg_left (le hr') hr0).trans h', ?_⟩
  rintro e he
  simp only [mem_insert_iff, mem_singleton_iff] at he
  have cont : Continuous e := he.elim (fun he => he.symm ▸ h₁) (fun he => he.symm ▸ h₂)
  have le' (s) (hs : s ∈ Icc a b) : loopAvg f e (s, y) ≤ F (s, y) := by
    have n : 0 ≤ f (s, y) := hn _ ⟨hs, trivial⟩
    rcases he with rfl | rfl
    · exact (le_add_of_nonneg_left n).trans (le_add_of_nonneg_right (nloop hs _))
    · exact le_add_of_nonneg_left (add_nonneg n (nloop hs _))
  exact ⟨(mul_le_mul_of_nonneg_left (le' r hr') hr0).trans h',
    (setIntegral_mono_on (int_line (continuousOn_loopAvg hf cont) y)
      (int_line hc y) measurableSet_Icc le').trans hI⟩

/-! A rescaled cost envelope. -/

open Real (exp log)
variable {R L : ℝ}

def cost (R L r f : ℝ) :=
  exp (0.9 * R) * f + ((1 + L^2) * exp (-0.035 * R)) * r⁻¹

theorem anchor_le {r j d : ℝ} (hr : 0 < r) (hd : 0 ≤ d)
    (h : exp (-0.9 * R) ≤ r * j) :
    d ≤ r * cost R L r (j * d) := by
  unfold cost
  rw [mul_add]
  apply le_trans _ (le_add_of_nonneg_right (by positivity))
  rw [mul_left_comm]
  rw [← mul_assoc r, ← mul_assoc]
  apply le_mul_of_one_le_left hd
  apply le_trans _ (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)
  rw [← Real.exp_add, show 0.9 * R + -0.9 * R = 0 by ring, Real.exp_zero]

private theorem young {c d u v : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : v^2 ≤ c*d) :
    u*v ≤ c * (u^2 / 2) + d := by
  have hs : (u*v)^2 ≤ (c * (u^2 / 2) + d)^2 := by
    calc
      _ = u^2 * v^2 := by ring
      _ ≤ u^2 * (c*d) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ ≤ _ := by linarith only [sq_nonneg (c * (u^2 / 2)), sq_nonneg d]
  exact le_of_sq_le_sq hs (by positivity)

/-- The strip distortion is permitted to grow rapidly. Where plausible excess
curvature isn't included in the sampled density, the corridor is thin. -/
theorem strip_le (hR : 0 ≤ R) {r j d vr vt F₁ F₂ : ℝ} (hr : 0 < r) (hj : 0 ≤ j) (hd : 0 ≤ d)
    (hdist : r * vr^2 * vt^2 ≤ exp (0.79 * R) * j)
    (h : (F₁^2 + F₂^2 ≤ d) ∨
         (F₁^2 + F₂^2 ≤ d + L^2 ∧ r * j ≤ exp (-0.86 * R))) :
    (F₁ + F₂) * vr * vt ≤ cost R L r (j * d) := by
  let c := exp (0.825 * R)
  let s := exp (-0.035 * R) * r⁻¹
  have hc : 0 ≤ c := (Real.exp_pos _).le
  have hs : 0 ≤ s := by unfold s; positivity
  have hv : (vr * vt)^2 ≤ (c * j) * s := by
    calc
      _ ≤ exp (0.79 * R) * j * r⁻¹ := by
        rw [mul_comm _ r⁻¹, le_inv_mul_iff₀ hr, mul_pow, ← mul_assoc]
        exact hdist
      _ = _ := by
        rw [show 0.79 * R = 0.825 * R + -0.035 * R by ring, Real.exp_add]
        unfold c s
        ring
  rw [mul_assoc]
  apply le_trans (young (mul_nonneg hc hj) hs hv)
  have hadd : (F₁ + F₂)^2 / 2 ≤ F₁^2 + F₂^2 := by
    linarith only [sq_nonneg (F₁ - F₂)]
  unfold cost
  have hc' : c ≤ exp (0.9 * R) := Real.exp_le_exp.mpr (by linarith)
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_right hc' (mul_nonneg hj hd)) (le_refl _))
  rw [← mul_assoc _ j, mul_assoc (1 + L^2)]
  change _ ≤ c * j * d + (1 + L^2) * s
  rcases h with h | ⟨h, thin⟩
  · exact add_le_add
      (mul_le_mul_of_nonneg_left (hadd.trans h) (mul_nonneg hc hj))
      (le_mul_of_one_le_left hs (le_add_of_nonneg_right (sq_nonneg _)))
  · have hcs : c * j ≤ s := by
      unfold s
      rw [mul_comm _ r⁻¹, le_inv_mul_iff₀ hr,
        show -0.035 * R = 0.825 * R + -0.86 * R by ring,
        Real.exp_add, mul_left_comm r]
      exact mul_le_mul_of_nonneg_left thin hc
    linarith only
      [mul_le_mul_of_nonneg_left (hadd.trans h) (mul_nonneg hc hj),
       mul_le_mul_of_nonneg_left hcs (sq_nonneg L)]

omit [AddGroup G] [ContinuousAdd G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] in
theorem continuousOn_cost (ha : 0 < a)
    (hf : ContinuousOn f (Icc a b ×ˢ univ)) :
    ContinuousOn (fun x => cost R L x.1 (f x)) (Icc a b ×ˢ univ) :=
  (continuousOn_const.mul hf).add (continuousOn_const.mul
    (continuousOn_fst.inv₀ (fun _ h => (ha.trans_le h.1.1).ne')))

theorem cost_nonneg {r d : ℝ} (hr : 0 < r) (hd : 0 ≤ d) :
    0 ≤ cost R L r d := by unfold cost; positivity

def scale (R L : ℝ) :=
  4 * exp (-0.1 * R) + (1 + L^2) * exp (-0.025 * R)

omit [AddGroup G] [ContinuousAdd G] [μ.IsAddRightInvariant] in
theorem integral_cost_le (ha : 0 < a) (hab : a ≤ b)
    (hlen : log b - log a ≤ exp (0.01 * R))
    (hf : ContinuousOn f (Icc a b ×ˢ univ))
    (hE : (∫ x in (Icc a b ×ˢ univ), f x ∂(volume.prod μ)) ≤ 4 * exp (-R)) :
    (∫ x in (Icc a b ×ˢ univ), cost R L x.1 (f x) ∂(volume.prod μ)) ≤ scale R L := by
  have hi : IntegrableOn (fun x : ℝ × G => x.1⁻¹) (Icc a b ×ˢ univ) (volume.prod μ) :=
    int μ (continuousOn_fst.inv₀ fun _ h => (ha.trans_le h.1.1).ne')
  have inv : (∫ x in (Icc a b ×ˢ univ), x.1⁻¹ ∂(volume.prod μ)) = log b - log a := by
    rw [setIntegral_prod _ hi]
    simp only [Measure.restrict_univ, integral_const, probReal_univ, one_smul]
    have hb := ha.trans_le hab
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
      integral_inv_of_pos ha hb, Real.log_div hb.ne' ha.ne']
  unfold cost
  rw [integral_add ((int μ hf).integrable.const_mul _) (hi.integrable.const_mul _),
    integral_const_mul, integral_const_mul, inv]
  unfold scale
  apply add_le_add
  · apply (mul_le_mul_of_nonneg_left hE (Real.exp_pos _).le).trans
    rw [mul_left_comm, ← Real.exp_add, show 0.9 * R + -R = -0.1 * R by ring]
  · apply (mul_le_mul_of_nonneg_left hlen (by positivity)).trans
    rw [mul_assoc, ← Real.exp_add, show -0.035 * R + 0.01 * R = -0.025 * R by ring]

theorem tendsto_neg_exp {d : ℝ} (hd : d < 0) :
    Tendsto (fun R => exp (d * R)) atTop (nhds 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hd)

theorem tendsto_scale (L : ℝ) :
    Tendsto (fun R => scale R L) atTop (nhds 0) := by
  simpa only [scale, mul_zero, add_zero] using
    ((tendsto_neg_exp (d := -0.1) (by norm_num)).const_mul 4).add
      ((tendsto_neg_exp (d := -0.025) (by norm_num)).const_mul (1 + L^2))

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem strip_mono (hf : ContinuousOn f (Icc a b ×ˢ univ))
    (hn : ∀ x ∈ Icc a b ×ˢ univ, 0 ≤ f x) (he : Continuous e)
    {r : ℝ} (hr : r ∈ Icc a b) (y : G) :
    (∫ s in a..r, ∫ t in (0 : ℝ)..1, f (s, y + e t)) ≤
      ∫ s in Icc a b, loopAvg f e (s, y) := by
  simp only [intervalIntegral.integral_of_le hr.1, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_mono_set (int_line (continuousOn_loopAvg hf he) y) ?_
    (Eventually.of_forall (Icc_subset_Icc_right hr.2))
  exact (ae_restrict_mem measurableSet_Icc).mono fun s hs =>
    setIntegral_nonneg measurableSet_Icc fun _ _ => hn _ ⟨hs, trivial⟩

end Yamabe.Localization.Holonomy.Transfer

end

end

end OAI
