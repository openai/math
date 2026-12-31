module

public import OAI.Probability.Langlands.Cov.ResponseAPI
import OAI.Probability.Langlands.Cov.Lever
import OAI.Probability.Langlands.Cov.Smooth
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Convex.Deriv

/-!
# Differentiability via lever

In any frame, the right directional derivatives `b` exist by ray convexity.
Apply the squared lever inequality with:
* step `s • H` from 0,
* added noise of covariance `2s A`, whose scale we step by `s*B`.

Divide by `s^2`, take `s → 0+`. Quadratic terms in B cancel and we get that
`b (H+A) - b A - b H` vanishes (else choose B extreme); so b must be linear.
-/

noncomputable section

namespace OAI.Probability.Langlands.Cov

open scoped Matrix.Norms.Frobenius NumberTheory.Langlands.Matrix.Norms.Frobenius Matrix Topology
open Filter Set

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {f : Point ι → ℝ} {d : ℝ}

namespace Lever

private def b (f : Point ι → ℝ) (F : Frame ι) (H : Herm ι) : ℝ :=
  derivWithin (fun s ↦ f (ray F H s)) (Ioi 0) 0

variable (hf : HasLever f d) (F : Frame ι)
include hf

local notation "o" => F • (1 : Point ι)

private theorem ray_lim (H : Herm ι) :
    Tendsto (fun s ↦ (f (ray F H s) - f (o)) / s) (𝓝[>] 0) (𝓝 (b f F H)) := by
  have hc : ConvexOn ℝ univ (fun s ↦ f (ray F H s)) := by
    refine ⟨convex_univ, ?_⟩
    intro s _ t _ a b ha hb he
    have h := hf.2.1 b ⟨hb, by linarith⟩ (P := ray F H s) (Q := ray F H t)
    have he' : s + (t-s)*b = a*s + b*t := by linear_combination -s * he
    rw [line_ray, he', show 1-b = a by linarith] at h
    exact h
  have hd := hc.hasDerivWithinAt_rightDeriv_of_mem_interior (x := 0) (by simp)
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at hd
  apply hd.congr'
  filter_upwards with s
  simp [slope_def_field]

private theorem path_lim {α : Type} {l : Filter α} {s : α → ℝ} {γ : α → Herm ι} {H : Herm ι}
    (hs : Tendsto s l (𝓝[>] 0)) (hγ : Tendsto (fun x ↦ (s x)⁻¹ • γ x) l (𝓝 H)) :
    Tendsto (fun x ↦ (f (F • exp (γ x)) - f (o)) / s x) l (𝓝 (b f F H)) := by
  obtain ⟨L,hL⟩ := hf.lip
  obtain ⟨C,hC,U,hU,h⟩ := exists_dist_bound (contDiff_exp.contDiffAt (x := (0 : Herm ι)))
  have hs0 : Tendsto s l (𝓝 0) := hs.mono_right nhdsWithin_le_nhds
  have sp : ∀ᶠ x in l, 0 < s x := hs.eventually self_mem_nhdsWithin
  have t₁ : Tendsto (fun x ↦ s x • H) l (𝓝 0) := by simpa using hs0.smul_const H
  have t₂ : Tendsto γ l (𝓝 0) := by
    rw [← zero_smul ℝ H]
    exact (hs0.smul hγ).congr' <| sp.mono fun x hx ↦ smul_inv_smul₀ hx.ne' _
  have te : Tendsto (fun x ↦ |L| * (C * dist H ((s x)⁻¹ • γ x))) l (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := H)).dist hγ).const_mul C).const_mul |L|
  refine ((ray_lim hf F H).comp hs).congr_dist <|
    squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ te
  filter_upwards [t₁.eventually_mem hU, t₂.eventually_mem hU, sp] with x hx hy hp
  rw [Function.comp_apply, Real.dist_eq, ← sub_div, sub_sub_sub_cancel_right, abs_div,
    abs_of_pos hp, abs_sub_comm]
  apply (div_le_iff₀ hp).mpr
  apply (hL _ _).trans
  have he : dist (s x • H) (γ x) = dist H ((s x)⁻¹ • γ x) * s x := by
    simpa [smul_inv_smul₀ hp.ne', abs_of_pos hp, mul_comm] using
      dist_smul₀ (s x) H ((s x)⁻¹ • γ x)
  rw [ray, dist_smul, mul_assoc, mul_assoc, ← he]
  exact mul_le_mul (le_abs_self _) (h _ hx _ hy) (Point.dist_nonneg ..) (abs_nonneg _)

open scoped ComplexOrder

/-- Small covariance `2s A` (for positive `s`). -/
private def small (A : Point ι) (s : ℝ) : Point ι :=
  if hs : 0 < s then ⟨(2*s) • A.val, A.posDef.smul (by positivity)⟩ else A

private theorem add_noise_lim (H : Herm ι) (A : Point ι) (B : ℝ) :
    Tendsto (fun s ↦
      (f ((ray F H s).plus (scale (B*s) (F • small A s))) - f (o)) / s)
      (𝓝[>] 0) (𝓝 (b f F (H + A.herm))) := by
  let X (s : ℝ) := expH (s • H) + (Real.exp (2 * (B*s)) * (2*s)) • A.herm
  have X0 : X 0 = 1 := by simp [X]
  have de : HasDerivAt (fun s : ℝ ↦ expH (s • H)) ((2 : ℝ) • H) 0 := by
    have he := (differentiable_expH _).hasFDerivAt.comp_hasDerivAt _ <|
      (hasDerivAt_id' (0 : ℝ)).smul_const H
    simpa only [zero_smul, one_smul, fderiv_expH_zero_apply] using! he
  have dc : HasDerivAt (fun s ↦ Real.exp (2 * (B*s)) * (2*s)) 2 0 := by
    have h := hasDerivAt_id' (0 : ℝ)
    simpa using! (((h.const_mul B).const_mul 2).exp).mul (h.const_mul 2)
  have dX : HasDerivAt X ((2 : ℝ) • (H + A.herm)) 0 := by
    rw [smul_add]
    exact de.add (dc.smul_const A.herm)
  have dL : HasDerivAt (fun s ↦ logH (X s)) (H + A.herm) 0 := by
    have hd : DifferentiableAt ℝ logH (X 0) := by
      rw [X0]
      exact (contDiffAt_logH (n := 1) (1 : Point ι)).differentiableAt (by simp)
    have h := hd.hasFDerivAt.comp_hasDerivAt 0 dX
    rw [X0, fderiv_logH_one_apply, inv_smul_smul₀ (by norm_num)] at h
    exact h
  have t := dL.tendsto_slope_zero_right
  simp only [zero_add, X0, logH_one, sub_zero] at t
  refine (path_lim hf F (s := id) tendsto_id (γ := fun s ↦ logH (X s)) t).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [ray, scale_smul, ← smul_plus,
    show X s = ((exp (s • H)).plus (scale (B*s) (small A s))).herm by
      apply Herm.ext
      simp [X, small, show 0 < s from hs, expH, smul_smul],
    logH_herm, exp_log]
  rfl

omit hf in
private theorem divide_aux {s x y z w B n d r : ℝ} (hs : 0 < s)
    (h : (x - y - (z - w) - d * (B*s) * n)^2 ≤
      d^2*n*((s*r)^2+(B*s)^2*n)) :
    ((x-w)/s - (y-w)/s - (z-w)/s - d*B*n)^2 ≤ d^2*n*(r^2+B^2*n) := by
  rw [show _ - d*B*n = (x - y - (z - w) - d * (B*s) * n) / s by field_simp; ring,
    div_pow, div_le_iff₀ (by positivity)]
  exact h.trans (by apply le_of_eq; ring)

omit hf in
private theorem quadratic {x d n r : ℝ}
    (h : ∀ B : ℝ, (x - d*B*n)^2 ≤ d^2*n*(r^2+B^2*n)) :
    x = 0 := by
  by_cases hz : d*n=0
  · have e : x^2 ≤ 0 := by linear_combination h 0 + (d*r^2) * hz
    exact sq_eq_zero_iff.mp (le_antisymm e (sq_nonneg _))
  by_contra hx
  obtain ⟨B,hB⟩ : ∃ B, x*(d*n)*B = -(d^2*n*r^2+1)/2 :=
    ⟨_, mul_div_cancel₀ _ (mul_ne_zero hx hz)⟩
  have e : x^2 ≤ -1 := by linear_combination h B + 2 * hB
  linarith only [e, sq_nonneg x]

private theorem add_pos (H : Herm ι) (A : Point ι) :
    b f F (H + A.herm) = b f F H + b f F A.herm := by
  rw [← sub_eq_iff_eq_add, ← sub_eq_zero]
  apply quadratic (d := d) (n := Fintype.card ι) (r := ‖H‖)
  intro B
  have t₁ := add_noise_lim hf F H A B
  have t₂ := add_noise_lim hf F 0 A 0
  simp only [zero_add, ray, smul_zero, exp_zero, zero_mul, scale_zero] at t₂
  refine le_of_tendsto (((t₁.sub t₂).sub (ray_lim hf F H)).sub_const
    (d * B * Fintype.card ι) |>.pow 2) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have h := hf.lever_sq (ray F H s) (o) (F • small A s) (B*s)
  have sp : 0 < s := hs
  have he : dist (o) (ray F H s) = s * ‖H‖ := by
    simpa [abs_of_pos sp] using dist_ray F H 0 s
  rw [he] at h
  exact divide_aux sp h

omit hf in
private theorem translate_pos (H : Herm ι) :
    ∃ P Q : Point ι, H + P.herm = Q.herm := by
  have ht : Tendsto (fun r : ℝ ↦ r • H + 1) (𝓝[>] 0) (𝓝 (1 : Point ι).herm) := by
    change Tendsto _ _ (𝓝 (1 : Herm ι))
    simpa using ((continuous_id'.tendsto (0 : ℝ)).smul_const H |>.add_const 1).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨r, hr, he⟩ := ((eventually_mem_nhdsWithin (a := 0) (s := Ioi 0)).and
    (ht.eventually (eventually_expH_logH _))).exists
  have rp : 0 < r := hr
  let mul (P : Point ι) : Point ι := ⟨_, P.posDef.smul (inv_pos.mpr rp)⟩
  let Q := exp (logH (r • H + 1))
  refine ⟨mul 1, mul Q, ?_⟩
  change H + r⁻¹ • 1 = r⁻¹ • expH (logH (r • H + 1))
  rw [he, smul_add, inv_smul_smul₀ rp.ne']

private theorem add (H J : Herm ι) :
    b f F (H + J) = b f F H + b f F J := by
  obtain ⟨P,Q,h⟩ := translate_pos J
  rw [← add_left_inj (b f F P.herm), ← add_pos hf, add_assoc, add_assoc, ← add_pos hf,
    h, add_pos hf]

private theorem linear :
    ∃ L : Herm ι →L[ℝ] ℝ, ⇑L = b f F := by
  let g : Herm ι →+ ℝ := AddMonoidHom.mk' (b f F) (add hf F)
  obtain ⟨C,hC⟩ := hf.lip
  refine ⟨g.toRealLinearMap (AddMonoidHomClass.continuous_of_bound g C ?_), rfl⟩
  intro H
  apply le_of_tendsto (ray_lim hf F H).norm
  filter_upwards [self_mem_nhdsWithin] with s hs
  have sp : 0 < s := hs
  rw [Real.norm_eq_abs, abs_div, abs_of_pos sp]
  apply (div_le_iff₀ sp).mpr
  apply (hC _ _).trans
  rw [← ray_zero F H, dist_ray, zero_sub, abs_neg, abs_of_pos sp]
  exact le_of_eq (by ring)

omit hf in
private theorem upgrade {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (g : E → ℝ) (L : E →L[ℝ] ℝ)
    (h : ∀ {l : Filter E} {H : E},
      Tendsto norm l (𝓝[>] 0) → Tendsto (fun x ↦ ‖x‖⁻¹ • x) l (𝓝 H) →
      Tendsto (fun x ↦ (g x - g 0) / ‖x‖) l (𝓝 (L H))) :
    HasFDerivAt g L 0 := by
  rw [hasFDerivAt_iff_tendsto, tendsto_iff_ultrafilter]
  simp only [sub_zero]
  intro u hu
  rcases Ultrafilter.eventually_or.mp (show ∀ᶠ x in (u : Filter (E)), x = 0 ∨ x ≠ 0
    from Eventually.of_forall fun _ ↦ em _) with hz|hz
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hz] with x hx
    simp [hx]
  have hs : Tendsto norm (u : Filter (E)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨by simpa using (continuous_norm.tendsto 0).mono_left hu,
      hz.mono fun _ ↦ norm_pos_iff.mpr⟩
  let v := fun x : E ↦ ‖x‖⁻¹ • x
  have hm : Metric.sphere 0 1 ∈ u.map v := by
    change ∀ᶠ x in (u : Filter (E)), v x ∈ Metric.sphere 0 1
    filter_upwards [hz] with x hx
    simp [v, norm_smul, hx]
  obtain ⟨H,_,t⟩ := isCompact_iff_ultrafilter_le_nhds'.mp
    (isCompact_sphere (0 : E) 1) (u.map v) hm
  change Tendsto v (u : Filter (E)) (𝓝 H) at t
  have t₁ := h hs t
  have t₂ := (t₁.sub ((L.continuous.tendsto H).comp t)).norm
  rw [sub_self, norm_zero] at t₂
  apply t₂.congr'
  filter_upwards with x
  simp [v, div_eq_inv_mul, ← mul_sub]

private theorem differentiable : DifferentiableAt ℝ (fun H ↦ f (F • exp H)) 0 := by
  obtain ⟨L,hL⟩ := linear hf F
  refine ⟨L, upgrade _ L ?_⟩
  intro l H hs ht
  rw [exp_zero, hL]
  exact path_lim hf F hs ht

end Lever

public theorem HasLever.hasGradient (hf : HasLever f d) (F : Frame ι) :
    HasGradientAt (fun H ↦ f (F • exp H)) (response f F) 0 :=
  (Lever.differentiable hf F).hasGradientAt

end OAI.Probability.Langlands.Cov
