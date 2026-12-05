module

public import OAI.Yamabe.Surgery.ToricCorner.CenterProperties
import OAI.Yamabe.Surgery.ToricCorner.CenterPotential
import OAI.Yamabe.Surgery.ToricCorner.BoundsLemmas
import OAI.Yamabe.Surgery.ToricCorner.ShearIdentities
import OAI.Yamabe.Surgery.ToricCorner.ShearScale

namespace OAI

/-!
# The corner centers

This file proves `exists_center`. Construction takes place at unit common scale.
On the `y`-large end, the geometry of the exterior layer is exactly the
frozen-width shear tail with full Hessian correction. Thus we can import
metric bounds on both exterior ends from the ray field estimates. On the
bounded junction we use convexity and compactness. Finally, passing between
length units is just linear change of coordinates and preserves `P`, `Q`,
weight, etc.
-/

noncomputable section
open scoped ContDiff Matrix
open Filter Topology

namespace Yamabe.Surgery.ToricCorner.Center

variable {p : Vec}

private lemma proj_jet (i : Fin 2) :
    Jet (fun q => q i) p (fun v => v i) (fun _ _ => 0) :=
  Jet.linear (p := p) (ContinuousLinearMap.proj i : Vec →L[ℝ] ℝ)

private def rate (r : Seam) (p : Vec) : ℝ :=
  r.amt * deriv wave (p 0 / width r)

private def accel (r : Seam) (p : Vec) : ℝ :=
  r.amt * deriv (deriv wave) (p 0 / width r) / width r

private lemma rise_jet (r : Seam) (p : Vec) :
    Jet (rise r) p
      (fun v => v 1 + rate r p * v 0)
      (fun v w => accel r p * v 0 * w 0) := by
  have h0 : Jet (fun q => q 0 / width r) p
      (fun v => v 0 / width r) (fun _ _ => 0) := by
    simpa only [div_eq_inv_mul, mul_zero] using (proj_jet (p := p) 0).cmul (width r)⁻¹
  have h := (proj_jet 1).add
    (((h0.then_scalar wave_contDiff.contDiffAt).cmul (width r)).cmul r.amt)
  have hr := (width_pos r).ne'
  convert h using 1
  · rfl
  · funext v
    unfold rate
    field_simp
  · funext v w
    unfold accel
    simp only [mul_zero, zero_add]
    field_simp

private lemma rim_jet (r : Seam) (hq : rise r p ≠ 0) :
    Jet (rim r) p
      (fun v => deriv (ExceptionalProfile.F (width r)) (p 0) * v 0 -
        (rise r p)⁻¹ * (v 1 + rate r p * v 0) +
        ExceptionalProfile.a * (v 1 + r.bend.d / 2 * v 0))
      (fun v w =>
        ExceptionalProfile.U (width r) (p 0) * v 0 * w 0 -
        ((rise r p)⁻¹ * (accel r p * v 0 * w 0) +
          (-((rise r p)^2)⁻¹ * (v 1 + rate r p * v 0) * (w 1 + rate r p * w 0)))) := by
  have x := proj_jet (p := p) 0
  have hf := x.then_scalar (F_smooth (width r)).contDiffAt
  have hl := (rise_jet r p).then_scalar (Real.contDiffAt_log.mpr hq)
  have h := ((hf.sub (Jet.const 1)).sub hl).add
    (((proj_jet 1).add (x.cmul (r.bend.d / 2))).cmul ExceptionalProfile.a)
  unfold rim
  simpa only [(ExceptionalProfile.F_deriv_hasDerivAt (width_pos r) _).deriv, Real.deriv_log',
    deriv_inv, sub_zero, mul_zero, add_zero, zero_add] using h

private lemma rim_geometry (r : Seam) (hq : rise r p ≠ 0) :
    geometry (rim r) p = tail r (width r) 1 1 p := by
  -- Name displacement, slope, and acceleration consistently on both sides.
  change geometry (rim r) p =
    let q := rise r p
    let m := rate r p
    let u := 1 / q ^ 2
    MetricCoefficients.pack !![ExceptionalProfile.U (width r) (p 0) - 1 * (accel r p / q) + m^2*u, m*u; m*u, u]
      (ExceptionalProfile.V (width r) (p 0) + Real.log q - 1 * ((p 0*m + p 1 - q)/q))
  have hj := rim_jet r hq
  unfold geometry MetricCoefficients.pack
  dsimp
  apply Prod.ext
  · funext i j
    dsimp
    rw [hj.snd]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  · dsimp
    rw [hj.fst, rim, ← ExceptionalProfile.F_legendre (width_pos r)]
    field_simp
    ring

private lemma outer_tail (s : Sector) (hy : outerCutoff < p 1) :
    geometry (outer s) =ᶠ[𝓝 p] tail s.x.seam (width s.x.seam) 1 1 := by
  apply (geometry_congr (outer_rim s hy)).trans
  filter_upwards [(continuous_apply 1).continuousAt.eventually (lt_mem_nhds hy)]
    with q hq
  exact rim_geometry _ (rise_pos hq _).ne'

private lemma speed_constant (t : ℝ) :
    speed (fun _ => t) = fun _ => 0 := by funext; simp [speed]

private lemma pitch_constant {t : ℝ} (ht : 0 < t) : ValidPitch (fun _ => t) := by
  refine ⟨fun _ => ht, contDiff_const, ?_, ?_, ?_⟩ <;> simp [speed_constant]

private lemma tail_eq_ray (r : Seam) (t : ℝ) :
    tail r t 1 1 = rayField r (fun _ => t) 0 := by
  funext p
  symm
  apply rayField_flat
  · rw [speed_constant]
  · exact Real.smoothTransition.one_of_one_le (by linarith)

private lemma outer_bounds :
    ∃ R C : ℝ, outerCutoff < R ∧ 1 ≤ C ∧ ∀ (s : Sector) (p : Vec),
      0 ≤ p 0 → R ≤ p 1 →
        Bounds (geometry (outer s)) p C (max (p 0) 1) (max (p 1) 1) := by
  obtain ⟨C, hC, h⟩ := rayField_bounds
  obtain ⟨δ, hδ, hb⟩ := h 1 zero_lt_one
  let R := max (outerCutoff+1) (2/δ)
  have hR : outerCutoff < R := (lt_add_one _).trans_le (le_max_left _ _)
  refine ⟨R, C * 2^2, hR, by linarith, ?_⟩
  intro s p hx hy
  have hy1 := outerCutoff_large.trans (hR.le.trans hy)
  have hyp := zero_lt_one.trans_le hy1
  have hyδ : 2 ≤ δ * p 1 := by
    rw [mul_comm, ← div_le_iff₀ hδ]
    exact (le_max_right _ _).trans hy
  let r := s.x.seam
  obtain ⟨hl,hu⟩ := width_bounds r
  have hr := (hb r _ 0 p (pitch_constant (width_pos r)) hx hyp
    (fun _ _ => hu.trans hyδ)).2.1
  rw [← tail_eq_ray] at hr
  rw [max_eq_left hy1]
  refine (hr.congr (outer_tail s (hR.trans_le hy))).rebase (by norm_num)
    (hx.trans (le_max_left _ _)) hyp.le ?_ ?_ (by linarith) (by linarith)
  · have h1 := le_max_left (p 0) 1
    have h2 := le_max_right (p 0) 1
    apply max_le <;> linarith
  · have h1 := le_max_left (p 0) (width r)
    have h2 := le_max_right (p 0) (width r)
    apply max_le <;> linarith

private lemma potential_compact_bounds {M B : ℝ} {s : Sector} (hB : 1 ≤ B)
    (h : ∀ p : Vec, 0 ≤ p 0 → p 0 ≤ p 1 → (geometry (potential M s) p).IsPositive) :
    ∀ᶠ C in atTop, ∀ p : Vec, 0 ≤ p 0 → p 0 ≤ p 1 → p 1 ≤ B →
      Bounds (geometry (potential M s)) p C (max (p 0) 1) (max (p 1) 1) := by
  have hk : IsCompact (square B ∩ {p | p 0 ≤ p 1}) :=
    (square_compact B).inter_right
      (isClosed_le (continuous_apply 0) (continuous_apply 1))
  have hf := potential_smooth M s
  obtain ⟨C, _, hb⟩ := Bounds.exists_compact hk
    (fun _ _ => (geometry_smooth hf).contDiffAt.of_le (by simp))
    (fun p hp => h p (hp.1.1 0) hp.2)
    (fun p _ => (geometry_P hf p).le.trans (by norm_num))
  filter_upwards [eventually_ge_atTop (C * B^2)] with D hD p hx hy hyp
  have hr := hb p ⟨square_mem hx (hx.trans hy) (hy.trans hyp) hyp, hy⟩
  refine (hr.rebase hB zero_le_one zero_le_one
    (one_le_mul_of_one_le_of_one_le hB (le_max_right _ _)) ?_
    (one_le_mul_of_one_le_of_one_le hB (le_max_right _ _)) ?_).mono hD
  · rw [mul_one]
    exact max_le (hy.trans hyp) hB
  · rw [mul_one]
    exact max_le hyp hB

private structure Choice (M B C : ℝ) : Prop where
  starts : ∃ R, outerCutoff ≤ R ∧ Starts M R
  high : outerCutoff < B
  large : 1 ≤ C
  tail {s : Sector} {p : Vec} :
    s.Valid → 0 ≤ p 0 → B ≤ p 1 →
      geometry (potential M s) =ᶠ[𝓝 p] tail s.x.seam (width s.x.seam) 1 1
  bounds {s : Sector} {p : Vec} :
    s.Valid → 0 ≤ p 0 → 0 ≤ p 1 →
      Bounds (geometry (potential M s)) p C (max (p 0) 1) (max (p 1) 1)

private lemma choose : ∃ M B C, Choice M B C := by
  obtain ⟨R, D, hR, hD, ho⟩ := outer_bounds
  obtain ⟨M, hM⟩ := exists_start R
  obtain ⟨B, ht, hB⟩ := ((potential_tail M).and (eventually_ge_atTop R)).exists
  have high := hR.trans_le hB
  have he : ∀ᶠ C in atTop, ∀ (s : Sector), s.Valid → ∀ p : Vec,
      0 ≤ p 0 → p 0 ≤ p 1 →
      Bounds (geometry (potential M s)) p C (max (p 0) 1) (max (p 1) 1) := by
    apply eventually_uniform
    intro s hs
    have hg := potential_compact_bounds (outerCutoff_large.trans high.le)
      (fun p hx hy => potential_good hM hs hx hy fun hy' => (ho _ _ hx hy').good)
    filter_upwards [hg, eventually_ge_atTop D] with C hc hd p hx hy
    rcases le_total (p 1) B with hl|hl
    · exact hc p hx hy hl
    · exact ((ho s p hx (hB.trans hl)).mono hd).congr (geometry_congr (ht s hs p hx hl))
  obtain ⟨C, hb, hc⟩ := (he.and (eventually_ge_atTop 1)).exists
  refine ⟨M, B, C, ⟨R, hR.le, hM⟩, high, hc, ?_, ?_⟩
  · intro s p hs hx hy
    exact (geometry_congr (ht s hs p hx hy)).trans (outer_tail s (high.trans_le hy))
  · intro s p hs hx hy
    rcases le_total (p 0) (p 1) with h|h
    · exact hb s hs p hx h
    · rw [potential_geometry_swap M s]
      apply Bounds.swap _ ((geometry_smooth (potential_smooth M s.swap)).differentiable (by simp) _)
      simpa only [switch_mulVec_zero, switch_mulVec_one] using hb s.swap hs.swap (switch *ᵥ p)
        (by rwa [switch_mulVec_zero]) (by rwa [switch_mulVec_zero, switch_mulVec_one])

/-! Restoring the common length unit is linear pullback. -/

private def shrink (L : ℝ) : Mat := dil L⁻¹ L⁻¹

private lemma sh (L : ℝ) (p : Vec) (i : Fin 2) :
    (shrink L *ᵥ p) i = p i / L := by
  fin_cases i <;> simp [shrink, dil_mulVec, div_eq_inv_mul]

variable {M B C L : ℝ}

private lemma sh_det (hL : 0 < L) : (shrink L).det ≠ 0 :=
  dil_det_ne (inv_ne_zero hL.ne') (inv_ne_zero hL.ne')

private lemma sh_comm (hL : 0 < L) (A : Mat) (hA : A.det ≠ 0) (f : Vec → MetricCoefficients) :
    pullCoord A (pullCoord (shrink L) f) =
      pullCoord (shrink L) (pullCoord A f) := by
  have e : shrink L * A = A * shrink L := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [shrink, dil, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  rw [pullCoord_pullCoord (sh_det hL) hA, pullCoord_pullCoord hA (sh_det hL), e]

private lemma sh_germ {f g : Vec → MetricCoefficients}
    (h : f =ᶠ[𝓝 (shrink L *ᵥ p)] g) :
    pullCoord (shrink L) f =ᶠ[𝓝 p] pullCoord (shrink L) g := by
  have hc : ContinuousAt (fun q => shrink L *ᵥ q) p :=
    (matrixMap _).continuous.continuousAt
  filter_upwards [hc.eventually h] with q hq
  rw [pullCoord, pullCoord, hq]

private lemma sh_tail (r : Seam) (hL : 0 < L) (hy : outerCutoff < p 1 / L) :
    pullCoord (shrink L) (tail r (width r) 1 1) p = tail r (L * width r) 1 1 p := by
  have he : L * width r = width r / L⁻¹ := by rw [div_inv_eq_mul, mul_comm]
  rw [he]
  apply tail_dil (inv_ne_zero hL.ne') (width_pos r).ne'
  have hq := rise_pos (p := shrink L *ᵥ p) (by rwa [sh]) r
  have h : p 1 + r.amt * shearShift (width r / L⁻¹) (p 0) =
      L * rise r (shrink L *ᵥ p) := by
    rw [← he, rise, shift, sh, sh, shearShift, shearShift,
      mul_add, mul_div_cancel₀ _ hL.ne']
    ring_nf
  exact h.symm ▸ (mul_pos hL hq).ne'

private def scaled (M : ℝ) (s : Sector) (L : ℝ) : Vec → MetricCoefficients :=
  pullCoord (shrink L) (geometry (potential M s))

private lemma scaled_bounds (h : Choice M B C) {s : Sector}
    (hs : s.Valid) (hL : 0 < L) (hx : 0 ≤ p 0) (hy : 0 ≤ p 1) :
    Bounds (scaled M s L) p C (max (p 0) L) (max (p 1) L) := by
  have e (i : Fin 2) : max (p i) L = max ((shrink L *ᵥ p) i) 1 / L⁻¹ := by
    have hm : Monotone (fun t : ℝ => t * L) := fun _ _ h =>
      mul_le_mul_of_nonneg_right h hL.le
    rw [sh, div_inv_eq_mul]
    simpa [div_mul_cancel₀ _ hL.ne'] using
      (hm.map_max (a := p i / L) (b := 1)).symm
  rw [e, e 1]
  have hb := h.bounds (p := shrink L *ᵥ p) hs
    (by rw [sh]; positivity) (by rw [sh]; positivity)
  exact hb.pull_dil (inv_ne_zero hL.ne') (inv_ne_zero hL.ne')
    ((geometry_smooth (potential_smooth _ _)).differentiable (by simp) _)

private lemma center_conditions (h : Choice M B C) : CenterConditions (scaled M) B C where
  smooth s L _ := contDiff_iff_contDiffAt.mpr fun _ =>
    pullCoord_contDiffAt (geometry_smooth (potential_smooth _ _)).contDiffAt
  symm s L _ p := by
    rw [scaled, pullCoord, MetricCoefficients.pull_matrix]
    have he := geometry_symm (potential_smooth M s) (shrink L *ᵥ p)
    unfold Matrix.IsSymm at *
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, he, mul_assoc]
  swap s L hL := by
    unfold scaled
    rw [sh_comm hL _ (by simp), potential_geometry_swap M s]
  cross {s t L p} hs ht hm hL hx hy := by
    unfold scaled
    rw [sh_comm hL _ (by simp)]
    apply sh_germ
    obtain ⟨R, hR, hM⟩ := h.starts
    exact potential_geometry_cross hR hM hs ht hm
      (by rw [sh, hx, zero_div]) (by rw [sh]; positivity)
  tail {s L p} hs hL hx hy := by
    have hy' : B ≤ p 1 / L := (le_div_iff₀ hL).mpr hy
    have he := h.tail (p := shrink L *ᵥ p) hs (by rw [sh]; positivity) (by rwa [sh])
    apply (sh_germ he).trans
    filter_upwards [((continuous_apply 1).div_const L).continuousAt.eventually
      (lt_mem_nhds (h.high.trans_le hy'))] with q hq
    exact sh_tail _ hL hq
  bounds := scaled_bounds h
  tiny s L hL p := SmallDefects.pull
    ⟨(geometry_P (potential_smooth _ _) _).le, (geometry_Q (potential_smooth _ _) _).le⟩
    (sh_det hL) ((geometry_smooth (potential_smooth _ _)).differentiable (by simp) _)

end Yamabe.Surgery.ToricCorner.Center

namespace Yamabe.Surgery.ToricCorner

/-- Existence of compatible center data, using a regularized max of potentials. -/
public theorem exists_center : ∃ F B C, 1 ≤ B ∧ 1 ≤ C ∧ CenterConditions F B C := by
  obtain ⟨M, B, C, h⟩ := Center.choose
  exact ⟨_, B, C, Center.outerCutoff_large.trans h.high.le, h.large, Center.center_conditions h⟩

end Yamabe.Surgery.ToricCorner

end

end OAI
