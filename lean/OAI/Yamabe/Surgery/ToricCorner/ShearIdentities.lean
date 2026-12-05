module

public import OAI.Yamabe.Surgery.ToricCorner.ShearFar
import OAI.Yamabe.Surgery.ToricCorner.ExceptionalRampBounds
import OAI.Yamabe.Surgery.ToricCorner.PitchEstimates
import OAI.Yamabe.Surgery.ToricCorner.LabelLemmas
public import OAI.Yamabe.Surgery.ToricCorner.ShearScale
import OAI.Yamabe.Surgery.ToricCorner.ShearStrip

namespace OAI

/-!
# The seam core

On the inner part of the pin, before the shear is undone, the field
is simply the pullback of a diagonal pin ramp. Its curl, defect and
log-weight gradient estimates are the coordinate invariant ones.
The angular scale estimates, which remember coordinate directions,
carry across the shear because of the aspect ratio bound.
-/

noncomputable section
open scoped Matrix ContDiff
open Filter Topology

namespace Yamabe.Surgery.ToricCorner.Shear

/-- Linear shear. -/
private def sh (A : ℝ) : Mat := !![1, 0; A, 1]

private theorem det_sh (A : ℝ) : (sh A).det = 1 := by simp [sh]

private theorem inv_sh (A : ℝ) : (sh A)⁻¹ = sh (-A) := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sh, Matrix.mul_apply, Fin.sum_univ_two]

private theorem sh_fst (A : ℝ) (p : Vec) : (sh A *ᵥ p) 0 = p 0 := by
  simp [sh, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem sh_snd (a : Seam) (p : Vec) : (sh a.amt *ᵥ p) 1 = a.ax p := by
  simp [sh, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Seam.ax, add_comm]

variable {a : Seam} {s : ℝ} {w : ℝ → ℝ} {p : Vec} {r : ℝ}

private theorem core_wave (hs : 0 < s)
    (hx : a.amt = 0 ∨ |p 0| ≤ 2 * ExceptionalProfile.cut * s) :
    disp a.amt s p = a.ax p ∧ slope a.amt s p = a.amt ∧ accel a.amt s p = 0 := by
  rcases hx with ha|hx
  · simp [disp, Seam.ax, slope, accel, ha]
  have he := wave_eventuallyEq (z := p 0 / s)
    (by rwa [abs_div, abs_of_pos hs, div_le_iff₀ hs])
  have h₁ : shearShift s (p 0) = p 0 := by
    rw [shearShift, he.eq_of_nhds]
    field_simp
  exact ⟨by rw [disp, Seam.ax, h₁],
    by simp [slope, he.deriv_eq],
    by simp [accel, he.deriv.deriv_eq]⟩

private theorem sh_mul_diag (A u v : ℝ) :
    (sh A)ᵀ * !![u, 0; 0, v] * sh A = !![u + A^2*v, A*v; A*v, v] := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [sh] <;> ring

private theorem core_eq (hw : ValidPitch w)
    (hx : a.amt = 0 ∨ |p 0| ≤ 2 * ExceptionalProfile.cut * w (a.ax p)) :
    rayField a w r p = pullCoord (sh a.amt) (ExceptionalProfile.ramp w) p := by
  obtain ⟨hq,hm,ha⟩ := core_wave (hw.pos _) hx
  have hax : p 0 * a.amt + p 1 - a.ax p = 0 := by unfold Seam.ax; ring
  simp only [rayField, tail_eq_recipe, recipe, hq, hm, ha, hax, zero_div, mul_zero, sub_zero,
    pullCoord, ExceptionalProfile.ramp, ExceptionalProfile.rampAt, sh_fst, sh_snd]
  rw [MetricCoefficients.pull, MetricCoefficients.pack_matrix, sh_mul_diag, det_sh, Real.log_one, sub_zero]
  rfl

private theorem core_germ (hw : ValidPitch w)
    (hx : a.amt = 0 ∨ |p 0| < 2 * ExceptionalProfile.cut * w (a.ax p)) :
    rayField a w r =ᶠ[𝓝 p] pullCoord (sh a.amt) (ExceptionalProfile.ramp w) := by
  rcases hx with h|h
  · exact Eventually.of_forall (fun _ => core_eq hw (Or.inl h))
  · have hc : Continuous (fun z => 2 * ExceptionalProfile.cut * w (a.ax z)) :=
      continuous_const.mul (hw.smooth.continuous.comp (ax_continuous a))
    filter_upwards [(continuous_apply 0).abs.continuousAt.eventually_lt hc.continuousAt h]
      with z hz
    exact core_eq hw (Or.inr hz.le)

private theorem ax_cross (a : Seam) (p : Vec) :
    a.rev.ax (a.bend.cross *ᵥ p) = a.ax p := by
  rw [Seam.ax, Seam.ax, Bend.cross_mulVec_one, Bend.cross_mulVec_zero, ← a.amt_add_rev]
  ring

private theorem sh_cross (a : Seam) :
    sh a.rev.amt * a.bend.cross = dil (-1) 1 * sh a.amt := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, sh, Bend.cross, dil, ← a.amt_add_rev]

private theorem ramp_reflect (w : ℝ → ℝ) :
    pullCoord (dil (-1) 1) (ExceptionalProfile.ramp w) = ExceptionalProfile.ramp w := by
  have he (u v : ℝ) :
      (dil (-1) 1)ᵀ * !![u,0;0,v] * dil (-1) 1 = !![u,0;0,v] := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [dil]
  funext p
  simp [pullCoord, ExceptionalProfile.ramp, ExceptionalProfile.rampAt, dil_mulVec, ExceptionalProfile.stretchFactor_neg, ExceptionalProfile.U_neg, ExceptionalProfile.V_neg,
    MetricCoefficients.pull, MetricCoefficients.pack_matrix, he, dil_det]
  rfl

public theorem core_cross (hw : ValidPitch w)
    (hx : |p 0| ≤ 2 * ExceptionalProfile.cut * w (a.ax p)) :
    rayField a w r p = pullCoord a.bend.cross (rayField a.rev w r) p := by
  have hx' : |(a.bend.cross *ᵥ p) 0| ≤ 2 * ExceptionalProfile.cut * w (a.rev.ax (a.bend.cross *ᵥ p)) := by
    simpa [ax_cross] using hx
  rw [pullCoord, core_eq hw (Or.inr hx), core_eq hw (Or.inr hx')]
  change _ = pullCoord _ (pullCoord _ _) p
  rw [pullCoord_pullCoord (by simp [det_sh]) (by simp), sh_cross,
      ← pullCoord_pullCoord (by simp [dil_det]) (by simp [det_sh]), ramp_reflect]

/-- Shearing a diagonal matrix costs a factor of two in balance provided
the shear respects the scales. -/
private theorem sh_balanced {d : MetricCoefficients} {A X Y C : ℝ}
    (hg : d.IsPositive) (hb : d.Balanced C X Y) (hc : 0 < C) (hd : d.matrix 0 1 = 0)
    (hx : 0 ≤ X) (ha : |A| * X ≤ Y) :
    (d.pull (sh A)).Balanced (2 * C) X Y := by
  have hs : A^2 * X^2 ≤ Y^2 := by
    rw [← sq_abs A, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) ha _
  have hd' := (hg.swap 1 0).trans hd
  have hi : d.matrix⁻¹ 0 1 = 0 ∧ d.matrix⁻¹ 1 0 = 0 := by
    simp [Matrix.inv_def, Matrix.adjugate_fin_two, hd, hd']
  have hb' := hb.mono (D := 2*C) (by linarith)
  constructor
  · have he : (d.pull (sh A)).matrix 0 0 = d.matrix 0 0 + d.matrix 1 1 * A^2 := by
      simp only [MetricCoefficients.pull_matrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, hd, hd']
      simp [sh]
      ring
    rw [he, add_mul, mul_assoc, two_mul]
    exact add_le_add hb.x ((mul_le_mul_of_nonneg_left hs (hg.diag_pos 1).le).trans hb.y)
  · rw [MetricCoefficients.pull_matrix]
    simpa [Matrix.mul_apply, Fin.sum_univ_two, sh] using hb'.y
  · rw [MetricCoefficients.pull_inv_matrix, inv_sh]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    simpa [sh] using hb'.angularNormX
  · have he : (d.pull (sh A)).matrix⁻¹ 1 1 = d.matrix⁻¹ 1 1 + A^2 * d.matrix⁻¹ 0 0 := by
      rw [MetricCoefficients.pull_inv_matrix, inv_sh]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, hi.1, hi.2]
      simp [sh]
      ring
    rw [he, two_mul, add_mul]
    refine add_le_add hb.angularNormY ((mul_le_mul_of_nonneg_left hb.angularNormX (sq_nonneg A)).trans ?_)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hs hc.le

@[expose] public def CoreLaw (C : ℝ) : Prop :=
  ∀ (a : Seam) (w : ℝ → ℝ) (r : ℝ) (p : Vec),
    ValidPitch w → 0 ≤ p 0 → 0 < p 1 →
    let s := w (a.ax p)
    (a.amt = 0 ∨ p 0 < 2 * ExceptionalProfile.cut * s) →
    |a.amt| * max (p 0) s ≤ p 1 / 2 →
    disp a.amt s p ≠ 0 ∧
    Bounds (rayField a w r) p C (max (p 0) s) (p 1) ∧
    (speed w (a.ax p) = 0 ∨ ExceptionalProfile.cut * s < p 0 → SmallDefects (rayField a w r) p 0)

public theorem core_estimate : ∃ C : ℝ, 1 ≤ C ∧ CoreLaw C := by
  obtain ⟨C,hC,h⟩ := ExceptionalProfile.ramp_bounds
  refine ⟨2 * (C * 2^2), by linarith, ?_⟩
  intro a w r p hw hx hy s hi ha
  let X := max (p 0) s
  have hx' : 0 ≤ X := hx.trans (le_max_left ..)
  have he : |a.amt * p 0| ≤ p 1 / 2 := by
    rw [abs_mul, abs_of_nonneg hx]
    exact (mul_le_mul_of_nonneg_left (le_max_left (p 0) s) (abs_nonneg _)).trans ha
  obtain ⟨hz₁,hz₂⟩ : p 1 / 2 ≤ a.ax p ∧ a.ax p ≤ 2 * p 1 := by
    unfold Seam.ax
    constructor <;> linarith [(abs_le.mp he).1, (abs_le.mp he).2]
  have hz : 0 < a.ax p := (half_pos hy).trans_le hz₁
  have hi' : a.amt = 0 ∨ |p 0| < 2 * ExceptionalProfile.cut * s := by rwa [abs_of_nonneg hx]
  have hq := (core_wave (hw.pos (a.ax p)) (hi'.imp_right le_of_lt)).1
  refine ⟨hq.symm ▸ hz.ne', ?_⟩
  have hg := core_germ (r := r) hw hi'
  have hz' : 0 < (sh a.amt *ᵥ p) 1 := by rwa [sh_snd]
  have hf := (ExceptionalProfile.ramp_contDiffAt hw hz').differentiableAt (by simp)
  have hdet : (sh a.amt).det ≠ 0 := by simp [det_sh]
  constructor
  · have hb := h hw hz'
    rw [sh_fst, sh_snd, abs_of_nonneg hx] at hb
    have hxx : X ≤ 2 * X := by linarith
    have hb' := hb.rebase (k := 2) (by norm_num) hx' hz.le hxx hxx hz₂ (by linarith)
    have hm := sh_balanced hb'.good hb'.balanced hb'.pos (by rfl) hx'
      (ha.trans (half_le_self hy.le))
    have hm' := hb'.mono (le_mul_of_one_le_left hb'.pos.le (by norm_num : (1:ℝ) ≤ 2))
    exact (hm'.pull hdet hf hm).congr hg
  · intro ht
    have hspeed : speed w ((sh a.amt *ᵥ p) 1) = 0 ∨
        ExceptionalProfile.cut * w ((sh a.amt *ᵥ p) 1) ≤ |(sh a.amt *ᵥ p) 0| := by
      rw [sh_snd, sh_fst, abs_of_nonneg hx]
      exact ht.imp_right le_of_lt
    exact ((ExceptionalProfile.tiny_ramp hw hz' hspeed).pull hdet hf).congr hg

/-- Reuse the core law with zero shear and a thin constant pitch to get
bounds for the cusp. -/
public theorem cusp_of_core {C : ℝ} (h : CoreLaw C) : CuspLaw C := by
  intro p hx hy
  let a : Seam := ⟨.zero, false⟩
  have ha : a.amt = 0 := rfl
  let s := p 0 / (4 * ExceptionalProfile.cut)
  let w : ℝ → ℝ := fun _ => s
  have hs : 0 < s := div_pos hx (mul_pos (by norm_num) cut_pos)
  have hw : ValidPitch w := ValidPitch.const hs
  have hfar : 3 * ExceptionalProfile.cut * s < p 0 := by
    have he : 4 * ExceptionalProfile.cut * s = p 0 :=
      mul_div_cancel₀ _ (mul_pos (by norm_num) cut_pos).ne'
    exact (mul_lt_mul_of_pos_right (by linarith [cut_pos]) hs).trans_eq he
  obtain ⟨-,hb,ht⟩ := h a w 0 p hw hx.le hy (Or.inl ha)
    (by rw [ha, abs_zero, zero_mul]; positivity)
  have hg := far_germ (a := a) (r := 0) hw hfar
  rw [max_eq_left (lt_far hs hfar).le] at hb
  exact ⟨hb.congr hg.symm,(ht (Or.inr (cut_lt_far hs hfar))).congr hg.symm⟩

end Yamabe.Surgery.ToricCorner.Shear

end
end OAI

namespace OAI

noncomputable section
open scoped Matrix ContDiff
open Filter Topology

namespace Yamabe.Surgery.ToricCorner

public theorem tail_plain' (a : Seam) (s corr : ℝ) (p : Vec) (h : corr = 0 ∨ a.amt = 0) :
    tail a s corr 1 p = a.plain s p := by
  rw [← tail_plain]
  rcases h with rfl|ha
  · rfl
  · simp [tail, ha]

public theorem plain_cusp {a : Seam} {s : ℝ} {p : Vec} (hs : 0 < s)
    (hx : 3 * ExceptionalProfile.cut * s < p 0) :
    a.plain s p =
      MetricCoefficients.pack !![((p 0)^2)⁻¹, 0; 0, ((p 1)^2)⁻¹] (Real.log (p 0) + Real.log (p 1)) := by
  rw [← tail_plain]
  exact Shear.far_tail a hs hx 0

public theorem rayField_cusp {a w r} {p : Vec} (hw : ValidPitch w)
    (hx : 3 * ExceptionalProfile.cut * w (a.ax p) < p 0) :
    rayField a w r p =
      MetricCoefficients.pack !![((p 0)^2)⁻¹, 0; 0, ((p 1)^2)⁻¹] (Real.log (p 0) + Real.log (p 1)) :=
  Shear.far hw hx

public theorem rayField_cross {a w r} {p : Vec} (hw : ValidPitch w)
    (hx : |p 0| ≤ 2 * ExceptionalProfile.cut * w (a.ax p)) :
    rayField a w r p = pullCoord a.bend.cross (rayField a.rev w r) p :=
  Shear.core_cross hw hx

open Shear

/-- Estimates for the field in ray coordinates. Requires a thin pitch
(relative to the transverse momentum) only when the shear is active.
Outside the stretched ramp, both torsion bounds become arbitrarily
small with sufficient thinness; on the ramp, we still have the fixed
bound on P. The size constant does not depend on target torsion. -/
public theorem rayField_bounds :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ (a : Seam) (w : ℝ → ℝ) (r : ℝ) (p : Vec),
    ValidPitch w → 0 ≤ p 0 → 0 < p 1 →
    let s := w (a.ax p)
    (p 0 ≤ 3 * ExceptionalProfile.cut * s → a.amt ≠ 0 → s ≤ δ * p 1) →
    p 1 + a.amt * shearShift s (p 0) ≠ 0 ∧
    Bounds (rayField a w r) p C (max (p 0) s) (p 1) ∧
    (speed w (a.ax p) = 0 ∨ ExceptionalProfile.cut * s < p 0 →
      SmallDefects (rayField a w r) p ε) := by
  obtain ⟨C,hC,hcore⟩ := core_estimate
  have hcusp := cusp_of_core hcore
  refine ⟨C+1, by linarith, ?_⟩
  intro ε hε
  obtain ⟨η,hη,hη',hstrip⟩ := strip hcusp hε
  have hk : 0 < 6 * ExceptionalProfile.cut := mul_pos (by norm_num) cut_pos
  refine ⟨η / (6 * ExceptionalProfile.cut), div_pos hη hk, ?_⟩
  intro a w r p hw hx hy s hthin
  have hs : 0 < s := hw.pos _
  rcases lt_or_ge (3 * ExceptionalProfile.cut * s) (p 0) with hfar|hle
  · have hx' := lt_far hs hfar
    have hg := far_germ (a := a) (r := r) hw hfar
    obtain ⟨hb,ht⟩ := hcusp p (hs.trans hx') hy
    rw [max_eq_left hx'.le]
    exact ⟨(far_disp hs hfar a.amt).trans_ne hy.ne',
      (hb.congr hg).mono (le_add_of_nonneg_right zero_le_one),
      fun _ => (ht.congr hg).mono hε.le⟩
  have ha : |a.amt| * max (p 0) s < η * p 1 := by
    by_cases hz : a.amt = 0
    · rw [hz, abs_zero, zero_mul]
      exact mul_pos hη hy
    have hm : max (p 0) s ≤ 3 * ExceptionalProfile.cut * s :=
      max_le hle (le_mul_of_one_le_left hs.le (by linarith [ExceptionalProfile.cut_one]))
    refine (mul_le_of_le_one_left (hs.le.trans (le_max_right ..)) a.abs_amt_le).trans_lt ?_
    have h := hthin hle hz
    rw [div_mul_eq_mul_div, le_div_iff₀ hk] at h
    linarith only [hm, h, mul_pos hη hy]
  rcases lt_or_ge (p 0) (2 * ExceptionalProfile.cut * s) with hi|hlo
  · have ha' := mul_le_mul_of_nonneg_right hη' hy.le
    obtain ⟨hne,hb,ht⟩ := hcore a w r p hw hx hy (Or.inr hi)
      (ha.le.trans (by linarith only [ha']))
    exact ⟨hne,hb.mono (le_add_of_nonneg_right zero_le_one), fun h => (ht h).mono hε.le⟩
  · have hratio : |a.amt * p 0 / p 1| < η := by
      rw [abs_div, abs_mul, abs_of_nonneg hx, abs_of_pos hy, div_lt_iff₀ hy]
      exact (mul_le_mul_of_nonneg_left (le_max_left ..) (abs_nonneg _)).trans_lt ha
    obtain ⟨hne,hb,ht⟩ := hstrip a w r p hw hy hlo hle hratio
    exact ⟨hne,hb,fun _ => ht⟩

end Yamabe.Surgery.ToricCorner

end

end OAI
