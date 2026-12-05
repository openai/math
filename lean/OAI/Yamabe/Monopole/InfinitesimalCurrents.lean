module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Mul

namespace OAI

/-! Infinitesimal lemmas for currents. -/

set_option autoImplicit false

@[expose] public noncomputable section

namespace Yamabe.Monopole.Defect.PointwiseIdentity

open ContinuousLinearMap
open scoped ContDiff

variable {V W : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : V → W} {B : V → V →L[ℝ] W}

/-- Equivariance of a primitive induces equivariance of its differential. -/
lemma df_equiv (hf : ContDiff ℝ ∞ f)
    (a : V →L[ℝ] V) (b : W →L[ℝ] W)
    (he : ∀ v, f (a v) = b (f v)) (v w : V) :
    fderiv ℝ f (a v) (a w) = b (fderiv ℝ f v w) := by
  have hd (x : V) := ((contDiff_infty_iff_fderiv.mp hf).1 x).hasFDerivAt
  have h₁ := (hd (a v)).comp v a.hasFDerivAt
  have h₂ := b.hasFDerivAt.comp v (hd v)
  rw [show f ∘ a = b ∘ f from funext he] at h₁
  exact DFunLike.congr_fun (h₁.unique h₂) w

lemma df_zero (hf : ContDiff ℝ ∞ f) (v w : V)
    (a : ℝ → V) (h0 : a 0 = v) (ha : HasDerivAt a w 0)
    (he : ∀ t, f (a t) = f v) :
    fderiv ℝ f v w = 0 := by
  subst v
  have hd := ((contDiff_infty_iff_fderiv.mp hf).1 (a 0)).hasFDerivAt
  have h := hd.comp_hasDerivAt 0 ha
  rw [show f ∘ a = fun _ => f (a 0) from funext he] at h
  exact h.unique (hasDerivAt_const ..)

/-- Infinitesimal equivariance, as used in the current calculation. -/
def InfinitesimallyEquivariant (B : V → V →L[ℝ] W) (D : V → V) (L : W → W) : Prop :=
  ∀ v w, fderiv ℝ B v (D v) w + B v (D w) = L (B v w)

lemma InfinitesimallyEquivariant.of_path (hB : ContDiff ℝ ∞ B) {D : V → V} {L : W → W}
    (a : ℝ → V → V) (b : ℝ → W → W)
    (h0 : ∀ v, a 0 v = v)
    (ha : ∀ v, HasDerivAt (fun t => a t v) (D v) 0)
    (hb : ∀ r, HasDerivAt (fun t => b t r) (L r) 0)
    (he : ∀ t v w, B (a t v) (a t w) = b t (B v w)) :
    InfinitesimallyEquivariant B D L := by
  intro v w
  have hd := ((contDiff_infty_iff_fderiv.mp hB).1 (a 0 v)).hasFDerivAt
  have h := (hd.comp_hasDerivAt (f := fun t => a t v) 0 (ha v)).clm_apply (ha w)
  simp only [Function.comp_apply, h0, he] at h
  exact h.unique (hb _)

lemma InfinitesimallyEquivariant.add {D D' : V → V} {L L' : W → W}
    (h : InfinitesimallyEquivariant B D L) (h' : InfinitesimallyEquivariant B D' L') :
    InfinitesimallyEquivariant B (fun v => D v + D' v) (fun r => L r + L' r) := by
  intro v w
  rw [map_add, add_apply, map_add, add_add_add_comm, h, h']

/-- Scalar identities for both real and complex terms. -/
def skew (B : V → V →L[ℝ] W) (v p q : V) : W :=
  fderiv ℝ B v p q - fderiv ℝ B v q p

def rhs (B : V → V →L[ℝ] W) (v p q F : V) : W :=
  skew B v p q + B v F

lemma current_eq {D D' : V → V} {L L' : W → W}
    (h : InfinitesimallyEquivariant B D L) (h' : InfinitesimallyEquivariant B D' L')
    (v p q F : V) {dv dv' du : V}
    (hp : p = dv + D v) (hq : q = dv' + D' v)
    (hF : F = du + (D q - D' p)) :
    (fderiv ℝ B v dv q - fderiv ℝ B v dv' p + B v du) +
        (L (B v q) - L' (B v p)) =
      rhs B v p q F := by
  rw [← h, ← h', hF, rhs, skew, map_add, map_sub]
  -- only expand RHS's outer p, q slots
  have d₁ : fderiv ℝ B v p q =
      fderiv ℝ B v dv q + fderiv ℝ B v (D v) q := by rw [hp, map_add, add_apply]
  have d₂ : fderiv ℝ B v q p =
      fderiv ℝ B v dv' p + fderiv ℝ B v (D' v) p := by rw [hq, map_add, add_apply]
  rw [d₁, d₂]
  abel

lemma skew_linear (B : V →L[ℝ] V →L[ℝ] W) (v p q : V) :
    skew B v p q = B p q - B q p := by rw [skew, B.fderiv]

lemma skew_sub_df (hB : ContDiff ℝ ∞ B) (hf : ContDiff ℝ ∞ f)
    (v p q : V) :
    skew (fun x => B x - fderiv ℝ f x) v p q = skew B v p q := by
  have hf' := (contDiff_infty_iff_fderiv.mp hf).2
  rw [skew, skew, fderiv_fun_sub
    ((contDiff_infty_iff_fderiv.mp hB).1 v)
    ((contDiff_infty_iff_fderiv.mp hf').1 v)]
  simp only [sub_apply]
  rw [(hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq p q]
  abel

lemma norm_skew_le {C : ℝ} {v : V}
    (h : ‖fderiv ℝ B v‖ ≤ C) (p q : V) :
    ‖skew B v p q‖ ≤ C * (‖p‖ ^ 2 + ‖q‖ ^ 2) := by
  have hC := (norm_nonneg (fderiv ℝ B v)).trans h
  have hh (a b : V) : ‖fderiv ℝ B v a b‖ ≤ C * ‖a‖ * ‖b‖ :=
    ((fderiv ℝ B v).le_opNorm₂ a b).trans (by gcongr)
  calc
    _ ≤ _ := norm_sub_le ..
    _ ≤ C * ‖p‖ * ‖q‖ + C * ‖q‖ * ‖p‖ :=
      add_le_add (hh ..) (hh ..)
    _ = C * (2 * ‖p‖ * ‖q‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖p‖ - ‖q‖)]) hC

end Yamabe.Monopole.Defect.PointwiseIdentity

end

end OAI
