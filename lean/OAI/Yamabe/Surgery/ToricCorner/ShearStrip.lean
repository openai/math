module

public import OAI.Yamabe.Surgery.ToricCorner.ShearLimit

namespace OAI

/-!
# Estimates on the strip where the shear coefficient varies

Rescale at a point (x,y) on this strip by using x and y as units. In
these units the pitch is

    σ(u) = w(y u) / x,

and the developed coordinate is u = v₁ + A v₀ with A = a.amt * x / y.
The stretch disappears since x is larger than its support radius.
The width has controlled first jet at u = 1+A as long as |A| ≤ 1/2.
Thus the stability estimate applies for A sufficiently small.
-/

noncomputable section
open scoped Matrix ContDiff
open Filter Topology

namespace Yamabe.Surgery.ToricCorner.Shear

private def pitch (w : ℝ → ℝ) (x y u : ℝ) : ℝ := w (y * u) / x

variable {w : ℝ → ℝ} {x y : ℝ}

/-- Bounded derivative in normalized coordinates follows from bounded speed. -/
private theorem pitch_deriv (hw : ValidPitch w) (hx : 0 < x) {u : ℝ} (hu : 1/2 ≤ u)
    (hs : pitch w x y u ≤ 1) :
    ∃ t ∈ Set.Icc (0:ℝ) 12, HasDerivAt (pitch w x y) t u := by
  let s := pitch w x y u
  let t := deriv w (y * u) * y / x
  have hu₀ : 0 < u := lt_of_lt_of_le (by norm_num) hu
  have hs₀ : 0 < s := div_pos (hw.pos _) hx
  have he : u * t = s * speed w (y * u) := by
    have hne := (hw.pos (y * u)).ne'
    unfold t s pitch speed
    generalize w (y * u) = b at hne ⊢
    field_simp
  refine ⟨t, ⟨?_,?_⟩, ?_⟩
  · exact nonneg_of_mul_nonneg_right (he.symm ▸ mul_nonneg hs₀.le (hw.speed_nonneg _)) hu₀
  · apply le_of_mul_le_mul_left _ hu₀
    rw [he]
    exact (mul_le_mul hs (hw.speed_le _) (hw.speed_nonneg _) zero_le_one).trans (by linarith)
  · have hd := (hw.smooth.differentiable (by simp) (y * u)).hasDerivAt
    have hy : HasDerivAt (fun v => y * v) y u := by
      simpa using! (hasDerivAt_id' u).const_mul y
    exact (hd.comp u hy).div_const x

variable {a : Seam} {p : Vec} {r : ℝ}

private theorem pitch_dev (hy : 0 < y) :
    pitch w x y (dev (a.amt * x / y) p) = w (a.ax (dil x y *ᵥ p)) / x := by
  have he : y * dev (a.amt * x / y) p = a.ax (dil x y *ᵥ p) := by
    simp only [dev, Seam.ax, dil_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
  rw [pitch, he]

private theorem model_germ (hw : ValidPitch w) (hx : 0 < x) (hy : 0 < y)
    (hp : dil x y *ᵥ 1 = p)
    (hne : disp a.amt (w (a.ax p)) p ≠ 0)
    (hk : ExceptionalProfile.cut * w (a.ax p) < p 0) :
    pullCoord (dil x y) (rayField a w r) =ᶠ[𝓝 1]
      model (a.amt * x / y) (pitch w x y) (r * y) := by
  have hs : ContDiffAt ℝ ∞ (fun z => w (a.ax z)) p :=
    hw.smooth.comp_contDiffAt p (by unfold Seam.ax; fun_prop)
  have hd : ContinuousAt (fun z => disp a.amt (w (a.ax z)) z) p :=
    (disp_smooth contDiffAt_const hs contDiffAt_id (hw.pos _)).continuousAt
  have hks : ∀ᶠ z in 𝓝 p, ExceptionalProfile.cut * w (a.ax z) < z 0 :=
    (continuousAt_const.mul hs.continuousAt).eventually_lt (continuous_apply 0).continuousAt hk
  have hlim : Tendsto (fun z => dil x y *ᵥ z) (𝓝 1) (𝓝 p) :=
    hp ▸ (mulV (dil x y)).continuous.continuousAt
  filter_upwards [hlim.eventually (hd.eventually_ne hne), hlim.eventually hks] with z hnz hkz
  have hs₀ := hw.pos (a.ax (dil x y *ᵥ z))
  have he : Real.smoothTransition (2 - r * (dil x y *ᵥ z) 1) = cutoff (r * y) z := by
    simp [cutoff, dil_mulVec, mul_assoc]
  rw [pullCoord, rayField, tail_eq_recipe, ExceptionalProfile.stretchFactor_tail hs₀ _ (hkz.le.trans (le_abs_self _)),
    recipe_dil hx.ne' hy.ne' hs₀.ne' hnz, model, pitch_dev hy, he]

/-- Strip estimate, to be applied with a sufficiently small aspect ratio.
We give it also when the seam amount is zero (then no aspect condition). -/
public theorem strip {C ε : ℝ} (hC : CuspLaw C) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/2 ∧
    ∀ (a : Seam) (w : ℝ → ℝ) (r : ℝ) (p : Vec),
      ValidPitch w → 0 < p 1 →
      2 * ExceptionalProfile.cut * w (a.ax p) ≤ p 0 → p 0 ≤ 3 * ExceptionalProfile.cut * w (a.ax p) →
      |a.amt * p 0 / p 1| < η →
      disp a.amt (w (a.ax p)) p ≠ 0 ∧
      Bounds (rayField a w r) p (C+1) (max (p 0) (w (a.ax p))) (p 1) ∧
      SmallDefects (rayField a w r) p ε := by
  obtain ⟨η,hη,h⟩ := model_stability hC hε
  refine ⟨min η (1/2), lt_min hη (by norm_num), min_le_right .., ?_⟩
  intro a w r p hw hy hlo hhi haspect
  let x := p 0
  let y := p 1
  let s := w (a.ax p)
  let A := a.amt * x / y
  let σ := pitch w x y
  change 0 < y at hy
  change 2 * ExceptionalProfile.cut * s ≤ x at hlo
  change x ≤ 3 * ExceptionalProfile.cut * s at hhi
  change |A| < _ at haspect
  have hs : 0 < s := hw.pos _
  have hsx : 2 * s ≤ x :=
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) ExceptionalProfile.cut_one) hs.le).trans hlo
  have hsx' : s ≤ x := by linarith only [hs, hsx]
  have hx : 0 < x := hs.trans_le hsx'
  have hp : dil x y *ᵥ 1 = p := by
    funext i
    fin_cases i <;> simp [dil_mulVec, x, y]
  have hv : σ (1 + A) = s / x := by
    rw [← dev_one A, show σ (dev A 1) = w (a.ax (dil x y *ᵥ 1)) / x from pitch_dev hy, hp]
  have hb : σ (1 + A) ∈ Set.Icc (1/(3 * ExceptionalProfile.cut)) (1/2) := by
    rw [hv]
    exact ⟨(div_le_div_iff₀ (mul_pos (by norm_num) cut_pos) hx).mpr
      (by linarith only [hhi]), (div_le_iff₀ hx).mpr (by linarith only [hsx])⟩
  obtain ⟨ha,ha'⟩ := lt_min_iff.mp haspect
  obtain ⟨t,ht,hd⟩ := pitch_deriv (y := y) (u := 1+A) hw hx
    (by linarith only [(abs_lt.mp ha').1]) (hb.2.trans (by norm_num))
  obtain ⟨hn, hbound, htiny⟩ := h A σ t (r*y) ha hb hd ht
  have hne : disp a.amt s p ≠ 0 := by
    dsimp only [A] at hv hn
    rw [hv, disp_dil hx.ne' hy.ne', hp, div_ne_zero_iff] at hn
    exact hn.1
  have hk : ExceptionalProfile.cut * s < x :=
    (mul_lt_mul_of_pos_right (by linarith [cut_pos]) hs).trans_le hlo
  have hg := model_germ (r := r) hw hx hy hp hne hk
  have hf : DifferentiableAt ℝ (rayField a w r) (dil x y *ᵥ 1) := by
    rw [hp]
    exact (rayField_contDiffAt hw hne).differentiableAt (by simp)
  have h₁ := (hbound.congr hg).of_pull_dil hx.ne' hy.ne' hf
  have h₂ := (htiny.congr hg).of_pull (dil_det_ne hx.ne' hy.ne') hf
  rw [hp, one_mul, one_mul] at h₁
  rw [hp] at h₂
  rw [max_eq_left hsx']
  exact ⟨hne,h₁,h₂⟩

end Yamabe.Surgery.ToricCorner.Shear

end

end OAI
