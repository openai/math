module

public import OAI.NumberTheory.Vojta.Geometry.Numerical.SlopeBounds
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Vojta.Geometry.Numerical.MorseEstimate
import OAI.NumberTheory.Vojta.Geometry.Numerical.PositiveFunctionals
import OAI.NumberTheory.Vojta.Geometry.Numerical.ConeSeparation
import OAI.NumberTheory.Vojta.Geometry.LineBundle.RationalFunctions

/-!
# Pseudo-effective threshold versus Q-effectivity

As a substitute for the usual theory of big cones:
* Separate a non-big bundle from big bundles working purely in the group
  of line bundles with nonnegativity given by `QEff`.
* The separating functional must be numerical by the Morse argument
  (any numerically trivial twist of a very ample bundle is Q-effective).
* It therefore gives inequalities also on limits of effective classes,
  i.e., pseudo-effective classes, by passing to the rationally generated
  real space of numerical classes.
-/

namespace OAI.NumberTheory.Vojta.Geometry.Numerical

open CategoryTheory AlgebraicGeometry Additive

variable {k : Type} [Field k] [IsAlgClosed k] {X : Scheme.{0}}
    (π : X ⟶ Sp k) [IsProjective π] {L H : X.Line}
include π

theorem mem_of_qEff_smul (h : QEff L) (r : ℝ) (hr : 0 ≤ r) :
    r • numClass L ∈ pseudoeffective X := by
  obtain ⟨n, hn, h⟩ := h
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h' := mem_of_eff_smul _ h (r/n) (div_nonneg hr hn'.le)
  rwa [numClass_pow π, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, div_mul_cancel₀ _ hn'.ne'] at h'

private def candidates (L H : X.Line) : Set ℝ :=
  {t | 0 ≤ t ∧ numClass L - t • numClass H ∈ pseudoeffective X}

theorem mem_candidates {a b : ℕ} (hb : 0 < b) (h : QEff (L ^ b / H ^ a)) :
    (a : ℝ) / b ∈ candidates L H := by
  refine ⟨by positivity, ?_⟩
  have hb' : (b : ℝ) ≠ 0 := by positivity
  have h' := mem_of_qEff_smul π h (b : ℝ)⁻¹ (by positivity)
  rwa [numClass_div π, numClass_pow π, numClass_pow π,
    ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hb', one_smul, ← div_eq_inv_mul] at h'

public theorem le_threshold {a b : ℕ} (hg : GoodThreshold L H)
    (hb : 0 < b) (h : QEff (L ^ b / H ^ a)) :
    (a : ℝ) / b ≤ pseudoeffectiveThreshold L H :=
  hg.isLUB.1 (mem_candidates π hb h)

variable [IsIntegral X] [Smooth π]

theorem zero_of_null (d : Additive X.Line →+ ℝ)
    (hd : ∀ M, QEff M → 0 ≤ d (ofMul M)) (L : X.Line) (h : degrees L = 0) :
    d (ofMul L) = 0 := by
  obtain ⟨A, ha⟩ := IsProjective.exists_isVeryAmple π
  have hc : numClass L = 0 := Subtype.ext h
  have bound (z : ℤ) : z • d (ofMul L) ≤ d (ofMul A) := by
    rw [← map_zsmul, ← sub_nonneg, ← map_sub]
    exact hd (A / L ^ z) (qEff_of_numerical ha _ (by
      rw [numClass_div π, numClass_zpow π, hc, smul_zero, sub_zero]))
  by_contra ne
  rcases lt_or_gt_of_ne ne with h|h
  · obtain ⟨n, hn⟩ := exists_lt_nsmul (neg_pos.mpr h) (d (ofMul A))
    exact hn.not_ge (by simpa using bound (-n))
  · obtain ⟨n, hn⟩ := exists_lt_nsmul h (d (ofMul A))
    exact hn.not_ge (by simpa using bound n)

variable [Nontrivial X]

/-- A non-big bundle can be separated even on numerical space. -/
public theorem separator (hu : Big H) {M : X.Line} (hM : ¬ Big M) :
    ∃ F : NOne X →ₗ[ℝ] ℝ, F (numClass H) = 1 ∧ F (numClass M) ≤ 0 ∧
      ∀ x ∈ pseudoeffective X, 0 ≤ F x := by
  have := IsProjective.isProper π
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  obtain ⟨d, du, dm, hd⟩ := Separation.separate
    (fun a : Additive X.Line => QEff a.toMul) qEff_one (fun h k => h.mul k)
    (ofMul H) (ofMul M)
    (by
      intro a
      obtain ⟨n, he, _⟩ := (hu.eventually_eff_big a.toMul).exists
      refine ⟨-(n : ℤ), show QEff (a.toMul / H ^ (-(n : ℤ))) from ?_⟩
      rw [zpow_neg, zpow_natCast, div_inv_eq_mul, mul_comm]
      exact he.qEff)
    (by
      intro z hz n h
      change QEff (M ^ n / H ^ z) at h
      rw [← Int.toNat_of_nonneg hz.le, zpow_natCast] at h
      have b : Big (M ^ n) := by simpa using (hu.pow (show 0 < z.toNat by omega)).mul_qEff h
      cases n with
      | zero => exact not_big_one π (by simpa using b)
      | succ => exact hM (b.of_pow (by omega)))
  obtain ⟨F, hf⟩ := extends_linear (degrees_mul π) d
    (zero_of_null π d (fun _ => hd _))
  exact ⟨F, by rwa [hf], by rwa [hf], fun _ =>
    nonneg_of_pseudoeffective (fun _ h => by rw [hf]; exact hd _ h.qEff)⟩

omit [IsAlgClosed k] π [IsIntegral X] [Nontrivial X] in
theorem upper {F : NOne X →ₗ[ℝ] ℝ} (hu : F (numClass H) = 1)
    (nn : ∀ x ∈ pseudoeffective X, 0 ≤ F x) :
    F (numClass L) ∈ upperBounds (candidates L H) := by
  intro t ht
  have h := nn _ ht.2
  rwa [map_sub, map_smul, hu, smul_eq_mul, mul_one, sub_nonneg] at h

public theorem goodThreshold (hu : Big H) {a₀ b₀ : ℕ}
    (hb₀ : 0 < b₀) (h : QEff (L ^ b₀ / H ^ a₀)) :
    GoodThreshold L H := by
  have := IsProjective.isProper π
  have lub : IsLUB (candidates L H) (pseudoeffectiveThreshold L H) := by
    obtain ⟨_, one, _, nn⟩ := separator π hu (not_big_one π)
    exact isLUB_csSup ⟨_, mem_candidates π hb₀ h⟩ ⟨_, upper one nn⟩
  refine ⟨lub, fun a b hb ht => Big.qEff ?_⟩
  by_contra nb
  obtain ⟨F, one, bad, nn⟩ := separator π hu nb
  refine ht.not_ge ((lub.2 (upper one nn)).trans ?_)
  rw [numClass_div π, numClass_pow π, numClass_pow π, map_sub,
    map_nsmul, map_nsmul, one, nsmul_eq_mul, nsmul_eq_mul, mul_one,
    sub_nonpos, mul_comm] at bad
  exact (le_div_iff₀ (by positivity)).mpr bad

end OAI.NumberTheory.Vojta.Geometry.Numerical
