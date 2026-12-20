module

public import OAI.NumberTheory.ShaAV.Analytic.Gauss
public import OAI.NumberTheory.ShaAV.Disc.Eval
public import Mathlib.RingTheory.MvPowerSeries.Rename

/-!
# Gauss bound helpers for coefficient estimates

Convenience bounds for polynomials and ratios. We specify the
*reciprocal* of a (common) radius, to minimize division.
-/

public section

namespace SAV.MX

open OAI.NumberTheory.RankCircuits EC MvPowerSeries

variable {σ τ : Type*} [Finite σ] {w : World}
variable {R S B M : ℝ} {F G H : MvPowerSeries σ ℂ}

lemma gauss_homogeneous {ι : Type*} {P : MvPolynomial ι ℂ} {n : ℕ}
    {r : σ → ℝ} {x : ι → MvPowerSeries σ ℂ}
    (hP : P.IsHomogeneous n) (hB : 0 ≤ B)
    (hc : ∀ d, w.v (P.coeff d) ≤ M) (hx : ∀ i, w.Gauss r (x i) B) :
    w.Gauss r (MvPolynomial.aeval x P)
      (w.loss P.support.card * M * B ^ n) :=
  (w.hasSeries_aeval P fun i => (hx i).converges.hasSeries).gauss fun _ hy =>
    w.v_eval_le_of_isHomogeneous hP hB hc fun i => (hx i).bound _ hy

/-- Sup bound with reciprocal radius parameter. -/
abbrev Control (w : World) (R : ℝ) (F : MvPowerSeries σ ℂ) (B : ℝ) :=
  w.Gauss (fun _ => R⁻¹) F B

namespace Control

omit [Finite σ] in
lemma relax (h : Control w R F B) (hR : 0 < R) (hle : R ≤ S) :
    Control w S F B :=
  h.restrict fun _ => inv_anti₀ hR hle

lemma rename [Finite τ] (h : Control w R F B) (hR : 0 < R) (f : σ → τ) :
    Control w R (rename f F) B := by
  rw [rename_eq_subst]
  exact h.subst (fun i => w.gauss_X _ (f i)) (fun _ => inv_pos.mpr hR)
    (by simp)

private lemma lower (h : Control w R F B) (hR : 0 < R)
    (hB : 1 ≤ B) (hM : 1 ≤ M) :
    Control w (R * (w.loss 2 * B * M)) (F - C (constantCoeff F)) M⁻¹ := by
  have hc : w.v (constantCoeff F) ≤ B := by
    simpa using h.coeff_uniform (inv_pos.mpr hR) 0
  have hsub := h.sub ((w.gauss_C _ _).mono hc)
  rw [max_self] at hsub
  have ha : 1 ≤ w.loss 2 * B * M := by mist only [hB, hM]
  have hsh := hsub.shrink (by simp) (inv_pos.mpr (one_pos.trans_le ha))
    (inv_le_one_of_one_le₀ ha)
  unfold Control
  rw [mul_inv_rev]
  exact hsh.mono (by mist only [hB, hM])

lemma sharpen (h : Control w R F B) (hR : 0 < R)
    (hB : 1 ≤ B) (hc : w.v (constantCoeff F) ≤ 1) :
    Control w (R * (w.loss 2 * B)) F (w.loss 2) := by
  have h' := h.lower hR hB (le_refl (1 : ℝ))
  rw [mul_one, inv_one] at h'
  simpa only [sub_add_cancel, max_self, mul_one] using
    h'.add ((w.gauss_C _ _).mono hc)

lemma reciprocal (h : Control w R F B) (hR : 0 < R)
    (hB : 1 ≤ B) (hM : 1 ≤ M) (hc : M⁻¹ ≤ w.v (constantCoeff F))
    (hs : R * (w.loss 2 ^ 2 * B * M) ≤ S) :
    Control w S F⁻¹ (w.loss 2 * M) := by
  have h' := h.lower hR hB (M := w.loss 2 * M) (by mist only [hM])
  have h'' := h'.inv_loss (by mist only [hM]) (by mist only [hM, hc])
  rw [inv_inv] at h''
  exact relax h'' (by mist only [hR, hB, hM]) (by mist only [hR, hB, hM, hs])

lemma ratio (hF : Control w R F B) (hG : Control w R G B) (hR : 0 < R)
    (hB : 1 ≤ B) (hM : 1 ≤ M) (hc : M⁻¹ ≤ w.v (constantCoeff G))
    (he : H * G = F) (hh : w.v (constantCoeff H) ≤ 1)
    (hs : R * (w.loss 2 ^ 2 * B * M) ^ 2 ≤ S) :
    Control w S H (w.loss 2) := by
  have hle : R ≤ R * (w.loss 2 ^ 2 * B * M) := by mist only [hR, hB, hM]
  have h := (hF.relax hR hle).mul (hG.reciprocal hR hB hM hc le_rfl)
  have hn : constantCoeff G ≠ 0 := by mist +canonProp only [hM, hc]
  rw [← he, mul_assoc H, MvPowerSeries.mul_inv_cancel G hn, mul_one] at h
  exact (sharpen h (hR.trans_le hle) (by mist only [hB, hM]) hh).relax
    (by mist only [hR, hB, hM]) (by mist only [hR, hB, hM, hs])

end Control

end SAV.MX
