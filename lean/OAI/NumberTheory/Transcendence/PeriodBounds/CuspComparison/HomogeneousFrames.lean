module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ThetaInput
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.RotatedQuery
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Action
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Dial
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Maxwell
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Realify


noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison

open StateSpace Matrix
open scoped UpperHalfPlane MatrixGroups

namespace Skyline

/-! Action on the query. -/

private def forget (x : Duo → ℝ) : ThetaGates.Plane ℝ := fun b => x ((), b)

private lemma reword (τ : ℍ) (x : Duo → ℝ) :
    pairQ τ x = ThetaGates.Z τ (forget x) := rfl

private lemma moves (γ : SL(2,ℝ)) (τ : ℍ) (x : Duo → ℝ) :
    pairQ (γ • τ : ℍ) (scene Unit γ *ᵥ x) = pairQ τ x / UpperHalfPlane.denom γ τ := by
  have aux : forget (scene Unit γ *ᵥ x) = motion γ *ᵥ forget x := by
    funext b
    simp only [forget, mulVec, dotProduct, Fintype.sum_prod_type, scene_apply]
    simp
  rw [reword, reword, aux, Stars.rotate]

private lemma twist (γ : SL(2,ℝ)) {τ : ℍ} {g} (b : QueryRotation τ g) :
    QueryRotation (γ • τ) (scene Unit γ * g) := by
  obtain ⟨d, c, hc, e⟩ := b
  refine ⟨by simp [d], _, div_ne_zero hc (UpperHalfPlane.denom_ne_zero γ τ), fun x => ?_⟩
  rw [← mulVec_mulVec, moves, e, div_mul_eq_mul_div]

private lemma identity : QueryRotation UpperHalfPlane.I 1 :=
  ⟨det_one, 1, one_ne_zero, fun x => by rw [one_mulVec, one_mul, UpperHalfPlane.coe_I]⟩

private lemma standard (τ : ℍ) : QueryRotation τ (scene Unit τ.toSL2R) := by
  simpa only [UpperHalfPlane.toSL2R_smul_I, mul_one] using twist τ.toSL2R identity

/-! Read off the rotation. -/

variable {g : Matrix Duo Duo ℝ} {c : ℂ}

private lemma spin (h : ∀ x, plusQ (g *ᵥ x) = c * plusQ x) :
    g = realify (c • (1 : Matrix Unit Unit ℂ)) := by
  ext ⟨⟨⟩, i⟩ ⟨⟨⟩, j⟩
  specialize h (Pi.single ((), j) 1)
  rw [mulVec_single_one] at h
  cases i
  · replace h := congrArg Complex.re h
    cases j <;> simpa [plusQ, pairQ, coordQ, realify] using h
  · replace h := congrArg Complex.im h
    cases j <;> simpa [plusQ, pairQ, coordQ, realify] using h

private lemma angle (h : ∀ x, plusQ (g *ᵥ x) = c * plusQ x) :
    g.det = ‖c‖ ^ 2 := by rw [spin h, realify_det, det_unique]; simp

private lemma stabilize : QueryRotation UpperHalfPlane.I g ↔ Whirl g := by
  constructor
  · rintro ⟨d, c, _, h⟩
    refine ⟨c, (sq_eq_sq₀ (norm_nonneg c) zero_le_one).mp ?_, h⟩
    rw [← angle h, d, one_pow]
  · rintro ⟨c, n, h⟩
    exact ⟨by rw [angle h, n, one_pow], c, norm_ne_zero_iff.mp (n ▸ one_ne_zero), h⟩

private lemma freedom (τ : ℍ) (g) :
    QueryRotation τ g ↔ ∃ s, Whirl s ∧ g = scene Unit τ.toSL2R * s := by
  constructor
  · intro b
    have h := twist τ.toSL2R⁻¹ b
    rw [inv_smul_eq_iff.mpr τ.toSL2R_smul_I.symm] at h
    refine ⟨_, stabilize.mp h, ?_⟩
    rw [← mul_assoc, ← scene_mul, mul_inv_cancel, scene_one, one_mul]
  · rintro ⟨s, hs, rfl⟩
    simpa only [UpperHalfPlane.toSL2R_smul_I] using twist τ.toSL2R (stabilize.mpr hs)

/-! Thus freedom of frame doesn't affect the activation. -/

end Skyline

open Skyline

public theorem QueryActionLaws.of_prerequisites [ActLaw] [MaxwellActLaw] [DialLaw] : QueryActionLaws where
  moves := Skyline.moves
  standard := Skyline.standard
  freedom := Skyline.freedom
  orbit := by
    intro _ _ _ _ _ a ha
    have fixes (s) (hs : Whirl s) : a.act s = a := by
      obtain ⟨c, n, h⟩ := hs
      rw [spin h]
      have hc : c ≠ 0 := norm_ne_zero_iff.mp (n ▸ one_ne_zero)
      change a.label (c • 1) = a
      rw [ha.scalar hc, n, Real.log_one, dial_zero]
    have align (τ g) (b : QueryRotation τ g) : eclipse a τ = a.act g := by
      obtain ⟨s, hs, rfl⟩ := (Skyline.freedom τ g).mp b
      rw [act_mul (by simp) ((stabilize.mpr hs).1.trans_ne one_ne_zero), fixes s hs]
      rfl
    refine ⟨by rw [align _ _ identity, act_one], ?_, align, fixes⟩
    intro γ τ
    rw [align _ _ (twist γ (Skyline.standard τ)), act_mul (by simp) (by simp)]
    rfl

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
