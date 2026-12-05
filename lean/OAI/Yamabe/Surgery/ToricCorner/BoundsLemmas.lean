module

public import OAI.Yamabe.Surgery.ToricCorner.Bounds
public import OAI.Yamabe.Surgery.ToricCorner.FormsContinuity
public import OAI.Yamabe.Surgery.ToricCorner.Labels

namespace OAI

public section

noncomputable section
open scoped Matrix ContDiff
open Filter Topology

namespace Yamabe.Surgery.ToricCorner

variable {d : MetricCoefficients} {f g : Vec → MetricCoefficients} {p : Vec} {C D ε ε' X Y X' Y' : ℝ} {A : Mat}

theorem Bounds.congr (h : Bounds f p C X Y) (heq : g =ᶠ[𝓝 p] f) :
    Bounds g p C X Y :=
  ⟨heq.eq_of_nhds ▸ h.good, heq.eq_of_nhds ▸ h.lower, heq.eq_of_nhds ▸ h.upper,
   heq.eq_of_nhds ▸ h.balanced, P_congr heq ▸ h.p_le, defectNorm_congr heq ▸ h.q_le, logWeightGradientNorm_congr heq ▸ h.grad⟩

theorem SmallDefects.congr (h : SmallDefects f p ε) (heq : g =ᶠ[𝓝 p] f) :
    SmallDefects g p ε :=
  ⟨P_congr heq ▸ h.1, defectNorm_congr heq ▸ h.2⟩

theorem MetricCoefficients.Balanced.mono (h : d.Balanced C X Y) (hCD : C ≤ D) :
    d.Balanced D X Y :=
  ⟨h.x.trans hCD, h.y.trans hCD,
   h.angularNormX.trans (mul_le_mul_of_nonneg_right hCD (sq_nonneg _)),
   h.angularNormY.trans (mul_le_mul_of_nonneg_right hCD (sq_nonneg _))⟩

theorem Bounds.pos (h : Bounds f p C X Y) : 0 < C :=
  (MetricCoefficients.weight_pos _).trans_le h.upper

theorem Bounds.one_le (h : Bounds f p C X Y) : 1 ≤ C := by
  by_contra! ht
  exact ht.not_ge (((one_le_inv₀ h.pos).mpr ht.le).trans (h.lower.trans h.upper))

theorem Bounds.mono (h : Bounds f p C X Y) (hCD : C ≤ D) :
    Bounds f p D X Y :=
  ⟨h.good, ((inv_le_inv₀ (h.pos.trans_le hCD) h.pos).mpr hCD).trans h.lower, h.upper.trans hCD,
    h.balanced.mono hCD, h.p_le, h.q_le.trans hCD, h.grad.trans hCD⟩

theorem SmallDefects.mono (h : SmallDefects f p ε) (hε : ε ≤ ε') :
    SmallDefects f p ε' :=
  ⟨h.1.trans hε, h.2.trans hε⟩

theorem Bounds.rebase (h : Bounds f p C X Y) {k : ℝ} (hk : 1 ≤ k)
    (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hx : X ≤ k * X') (hx' : X' ≤ k * X)
    (hy : Y ≤ k * Y') (hy' : Y' ≤ k * Y) :
    Bounds f p (C * k^2) X' Y' := by
  have hk' : 0 < k := zero_lt_one.trans_le hk
  have hb := h.mono (D := C * k^2)
    (le_mul_of_one_le_right h.pos.le (one_le_pow₀ hk))
  refine ⟨hb.good, hb.lower, hb.upper, ?_, hb.p_le, hb.q_le, hb.grad⟩
  have step1 {x x' a : ℝ} (hx₀ : 0 ≤ x) (hx : x ≤ k * x') (hx' : x' ≤ k * x)
      (ha : 0 ≤ a) (ha' : a * x^2 ≤ C) : a * x'^2 ≤ C * k^2 :=
    calc
      _ ≤ a * (k * x)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (nonneg_of_mul_nonneg_right (hx₀.trans hx) hk') hx' _) ha
      _ = a * x^2 * k^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ha' (sq_nonneg k)
  have step2 {x x' a : ℝ} (hx₀ : 0 ≤ x) (hx : x ≤ k * x')
      (ha : a ≤ C * x^2) : a ≤ C * k^2 * x'^2 := by
    rw [mul_assoc, ← mul_pow]
    exact ha.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx₀ hx _) h.pos.le)
  exact ⟨step1 hX hx hx' (h.good.diag_pos _).le h.balanced.x,
    step1 hY hy hy' (h.good.diag_pos _).le h.balanced.y,
    step2 hX hx h.balanced.angularNormX, step2 hY hy h.balanced.angularNormY⟩

theorem SmallDefects.pull (h : SmallDefects f (A *ᵥ p) ε) (hA : A.det ≠ 0)
    (hf : DifferentiableAt ℝ f (A *ᵥ p)) :
    SmallDefects (pullCoord A f) p ε :=
  ⟨P_pull hA hf ▸ h.1, defectNorm_pull hA hf ▸ h.2⟩

theorem SmallDefects.of_pull (h : SmallDefects (pullCoord A f) p ε) (hA : A.det ≠ 0)
    (hf : DifferentiableAt ℝ f (A *ᵥ p)) :
    SmallDefects f (A *ᵥ p) ε :=
  ⟨P_pull hA hf ▸ h.1, defectNorm_pull hA hf ▸ h.2⟩

theorem Bounds.pull (h : Bounds f (A *ᵥ p) C X Y) (hA : A.det ≠ 0)
    (hf : DifferentiableAt ℝ f (A *ᵥ p))
    (hb : ((f (A *ᵥ p)).pull A).Balanced C X' Y') :
    Bounds (pullCoord A f) p C X' Y' :=
  ⟨h.good.pull hA,
   (h.lower.trans (h.good.pull_weight hA).symm.le),
   (h.good.pull_weight hA).le.trans h.upper, hb,
   (P_pull hA hf).le.trans h.p_le, (defectNorm_pull hA hf).le.trans h.q_le,
   (logWeightGradientNorm_pull hA hf h.good).le.trans h.grad⟩

theorem Bounds.of_pull (h : Bounds (pullCoord A f) p C X' Y') (hA : A.det ≠ 0)
    (hf : DifferentiableAt ℝ f (A *ᵥ p))
    (hb : (f (A *ᵥ p)).Balanced C X Y) :
    Bounds f (A *ᵥ p) C X Y :=
  have hg := (MetricCoefficients.pull_good_iff hA).mp h.good
  ⟨hg,
   h.lower.trans (hg.pull_weight hA).le,
   (hg.pull_weight hA).symm.le.trans h.upper, hb,
   (P_pull hA hf).symm.le.trans h.p_le, (defectNorm_pull hA hf).symm.le.trans h.q_le,
   (logWeightGradientNorm_pull hA hf hg).symm.le.trans h.grad⟩

theorem MetricCoefficients.pull_inv_matrix (d : MetricCoefficients) (A : Mat) :
    (d.pull A).matrix⁻¹ = A⁻¹ * d.matrix⁻¹ * A⁻¹ᵀ := by
  rw [pull_matrix, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv, mul_assoc]

theorem MetricCoefficients.Balanced.swap (h : d.Balanced C X Y) :
    (d.pull switch).Balanced C Y X := by
  have hi : switch⁻¹ = switch := by
    apply Matrix.inv_eq_left_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [switch, Matrix.mul_apply, Fin.sum_univ_two]
  constructor
  · rw [MetricCoefficients.pull_matrix]
    simpa [switch, Matrix.mul_apply, Fin.sum_univ_two] using h.y
  · rw [MetricCoefficients.pull_matrix]
    simpa [switch, Matrix.mul_apply, Fin.sum_univ_two] using h.x
  · rw [MetricCoefficients.pull_inv_matrix, hi]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    simpa [switch] using h.angularNormY
  · rw [MetricCoefficients.pull_inv_matrix, hi]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    simpa [switch] using h.angularNormX

theorem Bounds.swap (h : Bounds f (switch *ᵥ p) C X Y) (hf : DifferentiableAt ℝ f (switch *ᵥ p)) :
    Bounds (pullCoord switch f) p C Y X :=
  h.pull (by simp [switch]) hf h.balanced.swap

theorem SmallDefects.swap (h : SmallDefects f (switch *ᵥ p) ε)
    (hf : DifferentiableAt ℝ f (switch *ᵥ p)) :
    SmallDefects (pullCoord switch f) p ε :=
  h.pull (by simp [switch]) hf

section dil

/-- Diagonal scaling, for changing coordinate units. -/
@[expose] def dil (a b : ℝ) : Mat := !![a, 0; 0, b]

variable {a b : ℝ}

theorem dil_det (a b : ℝ) : (dil a b).det = a * b := by simp [dil]

theorem dil_det_ne (ha : a ≠ 0) (hb : b ≠ 0) : (dil a b).det ≠ 0 :=
  dil_det a b ▸ mul_ne_zero ha hb

theorem dil_inv (ha : a ≠ 0) (hb : b ≠ 0) : (dil a b)⁻¹ = dil a⁻¹ b⁻¹ := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dil, Matrix.mul_apply, Fin.sum_univ_two, ha, hb]

theorem dil_mulVec (a b : ℝ) (p : Vec) : dil a b *ᵥ p = ![a * p 0, b * p 1] := by
  funext i
  fin_cases i <;> simp [dil, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem MetricCoefficients.Balanced.pull_dil (h : d.Balanced C X Y) (ha : a ≠ 0) (hb : b ≠ 0) :
    (d.pull (dil a b)).Balanced C (X / a) (Y / b) := by
  constructor
  · refine (le_of_eq ?_).trans h.x
    rw [MetricCoefficients.pull_matrix]
    simp [Matrix.mul_apply, Fin.sum_univ_two, dil]
    field_simp
  · refine (le_of_eq ?_).trans h.y
    rw [MetricCoefficients.pull_matrix]
    simp [Matrix.mul_apply, Fin.sum_univ_two, dil]
    field_simp
  · rw [MetricCoefficients.pull_inv_matrix, dil_inv ha hb]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    simp [dil]
    field_simp
    exact div_le_div_of_nonneg_right h.angularNormX (sq_nonneg _)
  · rw [MetricCoefficients.pull_inv_matrix, dil_inv ha hb]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    simp [dil]
    field_simp
    exact div_le_div_of_nonneg_right h.angularNormY (sq_nonneg _)

theorem MetricCoefficients.Balanced.of_pull_dil (h : (d.pull (dil a b)).Balanced C X Y)
    (ha : a ≠ 0) (hb : b ≠ 0) : d.Balanced C (X * a) (Y * b) := by
  have h' := h.pull_dil (inv_ne_zero ha) (inv_ne_zero hb)
  rwa [MetricCoefficients.pull_pull _ (dil_det_ne ha hb) (dil_det_ne (inv_ne_zero ha) (inv_ne_zero hb)),
    ← dil_inv ha hb, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (dil_det_ne ha hb)),
    MetricCoefficients.pull_one, div_inv_eq_mul, div_inv_eq_mul] at h'

theorem Bounds.pull_dil (h : Bounds f (dil a b *ᵥ p) C X Y) (ha : a ≠ 0) (hb : b ≠ 0)
    (hf : DifferentiableAt ℝ f (dil a b *ᵥ p)) :
    Bounds (pullCoord (dil a b) f) p C (X / a) (Y / b) :=
  h.pull (dil_det_ne ha hb) hf (h.balanced.pull_dil ha hb)

theorem Bounds.of_pull_dil (h : Bounds (pullCoord (dil a b) f) p C X Y)
    (ha : a ≠ 0) (hb : b ≠ 0) (hf : DifferentiableAt ℝ f (dil a b *ᵥ p)) :
    Bounds f (dil a b *ᵥ p) C (X * a) (Y * b) :=
  h.of_pull (dil_det_ne ha hb) hf (h.balanced.of_pull_dil ha hb)

end dil

section compact

private def height (f : Vec → MetricCoefficients) (p : Vec) : ℝ :=
  let d := f p
  max (max (max d.weight⁻¹ d.weight) (max (defectNorm f p) (logWeightGradientNorm f p)))
      (max (max (d.matrix 0 0) (d.matrix 1 1)) (max (d.matrix⁻¹ 0 0) (d.matrix⁻¹ 1 1)))

private theorem height_iff (hg : (f p).IsPositive) (hp : normalizedCurl f p ≤ 1/1000000)
    (hC : 0 < C) :
    height f p ≤ C ↔ Bounds f p C 1 1 := by
  have he : (f p).weight⁻¹ ≤ C ↔ C⁻¹ ≤ (f p).weight := by
    rw [← inv_le_inv₀ (MetricCoefficients.weight_pos _) (inv_pos.mpr hC), inv_inv]
  simp only [height, max_le_iff, he]
  constructor
  · rintro ⟨⟨⟨h₁,h₂⟩,h₃,h₄⟩,⟨hx,hy⟩,hx',hy'⟩
    refine ⟨hg,h₁,h₂,⟨?_,?_,?_,?_⟩,hp,h₃,h₄⟩ <;> simpa
  · intro h
    exact ⟨⟨⟨h.lower,h.upper⟩,h.q_le,h.grad⟩,
      ⟨by simpa using h.balanced.x, by simpa using h.balanced.y⟩,
      by simpa using h.balanced.angularNormX, by simpa using h.balanced.angularNormY⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → Vec → MetricCoefficients} {x : E × Vec}

private theorem height_continuousAt (hf : ContDiffAt ℝ 1 (Function.uncurry F) x)
    (hg : (F x.1 x.2).IsPositive) :
    ContinuousAt (fun y : E × Vec => height (F y.1) y.2) x := by
  have hd := hf.continuousAt
  have hw := (hg.weight_contDiffAt.comp x hf).continuousAt
  have hm (i : Fin 2) := continuousAt_pi.mp (continuousAt_pi.mp hd.fst i) i
  exact (((hw.inv₀ (MetricCoefficients.weight_pos _).ne').max hw).max
    ((continuousAt_defectNorm_family hf hg).max (continuousAt_logWeightGradientNorm_family hf hg))).max
    (((hm 0).max (hm 1)).max
      ((continuousAt_inv_entry hd hg 0 0).max (continuousAt_inv_entry hd hg 1 1)))

theorem Bounds.exists_compact {K : Set Vec} (hk : IsCompact K)
    (hf : ∀ p ∈ K, ContDiffAt ℝ 1 f p) (hg : ∀ p ∈ K, (f p).IsPositive)
    (hp : ∀ p ∈ K, normalizedCurl f p ≤ 1/1000000) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p ∈ K, Bounds f p C 1 1 := by
  have hc : ContinuousOn (height f) K := by
    intro p hp
    have h := height_continuousAt (F := fun _ : Vec => f) (x := (p,p))
      ((hf p hp).comp (f := Prod.snd) _ (by fun_prop)) (hg p hp)
    exact (h.comp (f := fun p => (p,p)) (by fun_prop)).continuousWithinAt
  obtain ⟨C,hC⟩ := (hk.image_of_continuousOn hc).bddAbove
  refine ⟨max C 1, le_max_right .., fun p hpK =>
    (height_iff (hg _ hpK) (hp _ hpK) (zero_lt_one.trans_le (le_max_right ..))).mp ?_⟩
  exact (hC (Set.mem_image_of_mem _ hpK)).trans (le_max_left ..)

/-- Stability of unit scale bounds on the symmetric locus, near a zero-torsion model. -/
theorem Bounds.stability (h : Bounds (F x.1) x.2 C 1 1)
    (ht : SmallDefects (F x.1) x.2 0) (hf : ContDiffAt ℝ 1 (Function.uncurry F) x)
    (hCD : C < D) (hε : 0 < ε) :
    ∀ᶠ y : E × Vec in 𝓝 x, (F y.1 y.2).matrix 0 1 = (F y.1 y.2).matrix 1 0 →
      Bounds (F y.1) y.2 D 1 1 ∧ SmallDefects (F y.1) y.2 ε := by
  have h₀ := ((height_iff h.good h.p_le h.pos).mpr h).trans_lt hCD
  have he : ContinuousAt (fun y : E × Vec => (F y.1 y.2).matrix 0 0) x :=
    continuousAt_pi.mp (continuousAt_pi.mp hf.continuousAt.fst 0) 0
  have hd : ContinuousAt (fun y : E × Vec => (F y.1 y.2).matrix.det) x :=
    (det_contDiff.comp_contDiffAt x hf).continuousAt
  have hp := continuousAt_P_family hf h.good
  filter_upwards [(height_continuousAt hf h.good).eventually (gt_mem_nhds h₀),
    hp.eventually (gt_mem_nhds (ht.1.trans_lt (by positivity : (0:ℝ) < 1/1000000))),
    hp.eventually (gt_mem_nhds (ht.1.trans_lt hε)),
    (continuousAt_defectNorm_family hf h.good).eventually (gt_mem_nhds (ht.2.trans_lt hε)),
    he.eventually (lt_mem_nhds (h.good.diag_pos 0)),
    hd.eventually (lt_mem_nhds h.good.det_pos)] with y hheight hp hp' hq hu hdet
  intro hs
  exact ⟨(height_iff (MetricCoefficients.good_iff.mpr ⟨hs,hu,hdet⟩) hp.le (h.pos.trans hCD)).mp hheight.le,
    hp'.le, hq.le⟩

end compact

end Yamabe.Surgery.ToricCorner

end

end

end OAI
