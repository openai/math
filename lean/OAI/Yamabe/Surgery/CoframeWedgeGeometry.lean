module

public import OAI.Yamabe.Surgery.CoframeWedgeIdentities

namespace OAI

/-! # Geometry of a single complex one-form

We use the metric (possibly degenerate) and area of a complex
one-form. Together these determine the one-form up to phase.
-/

public section
noncomputable section
namespace Yamabe.Surgery

open Manifolds
open scoped ComplexConjugate

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  (e : Alternating E ℂ 1)

theorem to1_rePart (x : E) : (rePart e).to1 x = (e.to1 x).re := rfl

theorem to1_imPart (x : E) : (imPart e).to1 x = (e.to1 x).im := rfl

theorem to1_conjPart (x : E) : (conjPart e).to1 x = conj (e.to1 x) := rfl

theorem to1_complex (a : Alternating E ℝ 1) (x : E) : (complex a).to1 x = ↑(a.to1 x) := rfl

theorem to1_complexPair (a b : Alternating E ℝ 1) (x : E) :
    (complexPair a b).to1 x = ⟨a.to1 x,b.to1 x⟩ :=
  complexPair_apply _ _ _

theorem to1_smul_complex (c : ℂ) (e : Alternating E ℂ 1) : Alternating.to1 (c • e) = c • e.to1 := rfl

theorem complexGram_inner (x y : E) : complexGram e x y = inner ℝ (e.to1 x) (e.to1 y) := rfl

theorem complexGram_re (x y : E) : complexGram e x y = (conj (e.to1 x) * e.to1 y).re := by
  rw [complexGram_inner, Complex.inner, mul_comm]

theorem complexArea_apply (v : Fin 2 → E) :
    complexArea e v =
      (e.to1 (v 0)).re * (e.to1 (v 1)).im - (e.to1 (v 1)).re * (e.to1 (v 0)).im :=
  Alternating.scalarWedge_one_one (rePart e) (imPart e) v

theorem complexArea_im (v : Fin 2 → E) :
    complexArea e v = (conj (e.to1 (v 0)) * e.to1 (v 1)).im := by
  rw [complexArea_apply, Complex.mul_im, Complex.conj_re, Complex.conj_im, neg_mul,
    sub_eq_add_neg, mul_comm (e.to1 (v 1)).re]

theorem complexGram_apply (x y : E) :
    complexGram e x y =
      (e.to1 x).re * (e.to1 y).re + (e.to1 x).im * (e.to1 y).im := by
  rw [complexGram_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]

theorem complexGram_symm (x y : E) : complexGram e x y = complexGram e y x :=
  real_inner_comm (e.to1 y) (e.to1 x)

theorem complexGram_self (x : E) : complexGram e x x = ‖e.to1 x‖ ^ 2 :=
  real_inner_self_eq_norm_sq (e.to1 x)

theorem complexGram_nonneg (x : E) : 0 ≤ complexGram e x x :=
  (complexGram_self e x).symm ▸ sq_nonneg _

theorem pull_complexGram (L : F →L[ℝ] E) (e : Alternating E ℂ 1) :
    Gram.pull L (complexGram e) = complexGram (Alternating.pull L e) := rfl

theorem pull_complexArea (L : F →L[ℝ] E) (e : Alternating E ℂ 1) :
    Alternating.pull L (complexArea e) = complexArea (Alternating.pull L e) :=
  Alternating.pull_scalarWedge L (rePart e) (imPart e)

@[simp] theorem complexGram_conjPart : complexGram (conjPart e) = complexGram e := by
  ext x y
  simp [complexGram_apply]

@[simp] theorem complexArea_conjPart : complexArea (conjPart e) = -complexArea e := by
  simp [complexArea]

@[simp] theorem complexArea_complexPair (a b : Alternating E ℝ 1) :
    complexArea (complexPair a b) = a ⋏ᵣ b := by
  simp [complexArea]

private theorem phase_pres {c : ℂ} (hc : ‖c‖ = 1) (x y : E) :
    conj (Alternating.to1 (c • e) x) * Alternating.to1 (c • e) y =
      conj (e.to1 x) * e.to1 y := by
  change conj (c * e.to1 x) * (c * e.to1 y) = _
  have hone : conj c * c = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
    simp
  rw [map_mul, mul_mul_mul_comm, hone, one_mul]

theorem complexGram_phase {c : ℂ} (hc : ‖c‖ = 1) : complexGram (c • e) = complexGram e := by
  ext x y
  rw [complexGram_re, phase_pres e hc, complexGram_re]

theorem complexArea_phase {c : ℂ} (hc : ‖c‖ = 1) : complexArea (c • e) = complexArea e := by
  ext v
  rw [complexArea_im, phase_pres e hc, complexArea_im]

@[simp] theorem complexGram_neg : complexGram (-e) = complexGram e := by
  simpa using complexGram_phase e (c := -1) (by simp)

@[simp] theorem complexArea_neg : complexArea (-e) = complexArea e := by
  simpa using complexArea_phase e (c := -1) (by simp)

/-- Metric and area determine a complex one-form up to phase,
including the degenerate case. -/
theorem phase_of_complexGram_complexArea {e f : Alternating E ℂ 1}
    (hg : complexGram e = complexGram f) (ha : complexArea e = complexArea f) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ e = c • f := by
  have hn (x : E) : ‖e.to1 x‖ = ‖f.to1 x‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by rw [← complexGram_self, ← complexGram_self, hg])
  have hp (x y : E) :
      conj (e.to1 x) * e.to1 y = conj (f.to1 x) * f.to1 y := by
    apply Complex.ext
    · rw [← complexGram_re, ← complexGram_re, hg]
    · let v : Fin 2 → E := Fin.cases x (fun _ => y)
      exact (complexArea_im e v).symm.trans
        ((DFunLike.congr_fun ha v).trans (complexArea_im f v))
  by_cases h : ∃ x, e.to1 x ≠ 0
  · obtain ⟨x,hx⟩ := h
    refine ⟨conj (f.to1 x) / conj (e.to1 x), ?_, ?_⟩
    · rw [norm_div, Complex.norm_conj, Complex.norm_conj, ← hn,
        div_self (norm_ne_zero_iff.mpr hx)]
    · ext v : 1
      rw [ContinuousAlternatingMap.smul_apply, e.apply_eq_to1, f.apply_eq_to1,
        smul_eq_mul, div_mul_eq_mul_div]
      exact (eq_div_iff (by simpa only [ne_eq, map_eq_zero])).mpr
        ((mul_comm ..).trans (hp x (v 0)))
  · push Not at h
    refine ⟨1, norm_one, ?_⟩
    rw [one_smul]
    ext v : 1
    rw [e.apply_eq_to1, f.apply_eq_to1, h]
    symm
    rw [← norm_eq_zero, ← hn, h, norm_zero]

end Yamabe.Surgery

end

end

end OAI
