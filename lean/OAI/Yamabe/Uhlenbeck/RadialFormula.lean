module
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

namespace OAI

/-!
# Coordinate calculations at a normal point; radial reconstruction

Purely Banach-space calculations needed for commutator/Bianchi in normal frames.
No Jacobi identity is needed since we work at a point with zero potential.
-/

set_option autoImplicit false

public noncomputable section

namespace Yamabe.Uhlenbeck.RadialGauge.Formula

open scoped ContDiff

variable
  {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Directional derivative, with differentiability at the point. -/
private structure Has (x a : D) (f : D → V) (b : V) : Prop where
  diff : DifferentiableAt ℝ f x
  eq : fderiv ℝ f x a = b

variable {x a : D}

private theorem Has.add {f g : D → V} {b c} (hf : Has x a f b) (hg : Has x a g c) :
    Has x a (fun y => f y + g y) (b + c) where
  diff := hf.diff.add hg.diff
  eq := by rw [fderiv_fun_add hf.diff hg.diff, add_apply, hf.eq, hg.eq]

private theorem Has.sub {f g : D → V} {b c} (hf : Has x a f b) (hg : Has x a g c) :
    Has x a (fun y => f y - g y) (b - c) where
  diff := hf.diff.sub hg.diff
  eq := by rw [fderiv_fun_sub hf.diff hg.diff, sub_apply, hf.eq, hg.eq]

private theorem Has.apply {f : D → U →L[ℝ] V} {g : D → U} {b c}
    (hf : Has x a f b) (hg : Has x a g c) :
    Has x a (fun y => f y (g y)) (f x c + b (g x)) where
  diff := hf.diff.clm_apply hg.diff
  eq := by
    rw [fderiv_clm_apply hf.diff hg.diff, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, hf.eq, hg.eq]

private theorem Has.linear {f : D → U} {b} (hf : Has x a f b) (L : U →L[ℝ] V) :
    Has x a (fun y => L (f y)) (L b) where
  diff := L.differentiableAt.comp x hf.diff
  eq := by
    change fderiv ℝ (L ∘ f) x a = _
    rw [(L.hasFDerivAt.comp x hf.diff.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, hf.eq]

private theorem has (d : D) {f : D → V} (hf : ContDiffAt ℝ ∞ f x) :
    Has x d f (fderiv ℝ f x d) :=
  ⟨hf.differentiableAt (by simp), rfl⟩

private theorem hasDiff (d : D) {f : D → V} (hf : ContDiffAt ℝ ∞ f x) :
    Has x d (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x d) :=
  has d (hf.fderiv_right (by simp))

private theorem sym {f : D → V} (hf : ContDiffAt ℝ ∞ f x) :
    IsSymmSndFDerivAt ℝ f x :=
  hf.isSymmSndFDerivAt (by simp)

/-- Curvature formula (B is the bracket). -/
@[expose] def curvature (B : U →L[ℝ] U →L[ℝ] U) (A : D → D →L[ℝ] U) (x a b : D) : U :=
  fderiv ℝ A x a b - fderiv ℝ A x b a + B (A x a) (A x b)

/-- Covariant derivative formula (R is the infinitesimal action). -/
@[expose] def cov (R : U →L[ℝ] V →L[ℝ] V) (A : D → D →L[ℝ] U)
    (v : D → V) (x a : D) : V :=
  fderiv ℝ v x a + R (A x a) (v x)

variable (B : U →L[ℝ] U →L[ℝ] U) (R : U →L[ℝ] V →L[ℝ] V)
  {A : D → D →L[ℝ] U} {v : D → V} {X Y Z : D → D}

theorem comm (hA : ContDiffAt ℝ ∞ A x) (h0 : A x = 0)
    (hv : ContDiffAt ℝ ∞ v x) (hX : ContDiffAt ℝ ∞ X x)
    (hY : ContDiffAt ℝ ∞ Y x) :
    fderiv ℝ (fun y => cov R A v y (Y y)) x (X x) -
        fderiv ℝ (fun y => cov R A v y (X y)) x (Y x) =
      R (curvature B A x (X x) (Y x)) (v x)
      + fderiv ℝ v x (fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x)) := by
  have h (d : D) {Z} (hZ : ContDiffAt ℝ ∞ Z x) :=
    (((hasDiff d hv).apply (has d hZ)).add
      ((((has d hA).apply (has d hZ)).linear R).apply (has d hv))).eq
  unfold cov curvature
  rw [h _ hY, h _ hX, sym hv (X x) (Y x), h0]
  simp only [zero_apply, zero_add, map_zero, add_zero, map_sub, sub_apply]
  abel

private def half (B : U →L[ℝ] U →L[ℝ] U) (A : D → D →L[ℝ] U)
    (x a : D) (Y : D → D) (c : D) : U :=
  curvature B A x (fderiv ℝ Y x a) c + fderiv ℝ (fderiv ℝ A) x a (Y x) c

private theorem d_curvature (hA : ContDiffAt ℝ ∞ A x) (h0 : A x = 0)
    (hY : ContDiffAt ℝ ∞ Y x) (hZ : ContDiffAt ℝ ∞ Z x) :
    fderiv ℝ (fun y => curvature B A y (Y y) (Z y)) x a =
      half B A x a Y (Z x) - half B A x a Z (Y x) := by
  have dy := has a hY
  have dz := has a hZ
  have da := has a hA
  have dda := hasDiff a hA
  unfold half curvature
  rw [((((dda.apply dy).apply dz).sub ((dda.apply dz).apply dy)).add
    (((da.apply dy).linear B).apply (da.apply dz))).eq]
  simp only [add_apply, h0, zero_apply, zero_add, map_zero, add_zero]
  abel

private theorem curvature_bracket (hA : ContDiffAt ℝ ∞ A x) (c : D) :
    curvature B A x (fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x)) c =
      half B A x (X x) Y c - half B A x (Y x) X c := by
  unfold half
  rw [sym hA (X x) (Y x), add_sub_add_right_eq_sub]
  simp only [curvature, map_sub, sub_apply]
  abel

theorem bianchi (hA : ContDiffAt ℝ ∞ A x) (h0 : A x = 0)
    (hX : ContDiffAt ℝ ∞ X x) (hY : ContDiffAt ℝ ∞ Y x)
    (hZ : ContDiffAt ℝ ∞ Z x) :
    fderiv ℝ (fun y => curvature B A y (Y y) (Z y)) x (X x) +
        fderiv ℝ (fun y => curvature B A y (Z y) (X y)) x (Y x) +
        fderiv ℝ (fun y => curvature B A y (X y) (Y y)) x (Z x) =
      curvature B A x (fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x)) (Z x) +
        curvature B A x (fderiv ℝ Z x (Y x) - fderiv ℝ Y x (Z x)) (X x) +
        curvature B A x (fderiv ℝ X x (Z x) - fderiv ℝ Z x (X x)) (Y x) := by
  rw [d_curvature _ hA h0 hY hZ, d_curvature _ hA h0 hZ hX, d_curvature _ hA h0 hX hY,
    curvature_bracket _ hA, curvature_bracket _ hA, curvature_bracket _ hA]
  abel

open Filter Topology

/-- The radial reconstruction identity. -/
theorem radial (hA : ContDiffAt ℝ ∞ A x) {c : D}
    (h : ∀ᶠ y in 𝓝 x, A y (y - c) = 0) (b : D) :
    fderiv ℝ (fun y => A y b) x (x - c) + A x b = curvature B A x (x - c) b := by
  have hx : A x (x - c) = 0 := h.self_of_nhds
  have hr : Has x b (fun y => y - c) b :=
    ⟨differentiableAt_id.sub_const _, by
      have dh : HasFDerivAt (fun y => y - c) (.id ℝ D) x := (hasFDerivAt_id x).sub_const c
      rw [dh.fderiv, ContinuousLinearMap.id_apply]⟩
  have he := ((has b hA).apply hr).eq
  rw [(show (fun y => A y (y - c)) =ᶠ[𝓝 x] (fun _ => 0) from h).fderiv_eq,
    fderiv_fun_const, Pi.zero_apply, zero_apply] at he
  have hb : Has x (x - c) (fun _ => b) 0 :=
    ⟨differentiableAt_const _, by simp⟩
  rw [curvature, ((has _ hA).apply hb).eq, hx, map_zero, zero_add, map_zero, zero_apply,
    add_zero, eq_neg_of_add_eq_zero_left he.symm, ← sub_eq_add_neg]

end Yamabe.Uhlenbeck.RadialGauge.Formula

end

end OAI
