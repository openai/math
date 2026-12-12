module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrames
public import OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedLineLift
import OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedTensorFrames


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open Matrix OAI.NumberTheory.Transcendence.MumfordTate.Spec OAI.NumberTheory.Transcendence.IteratedPeriods

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Entries as a column; in dual mode (`hot` true) as a row.
`frameCoords hot S` changes from flat to frame coordinates if
the columns of S are the frame in flat coordinates. -/
def frameCoords (hot : Bool) (S : Mat I) (x : I → ℂ) : I → ℂ :=
  if hot then x ᵥ* S else S⁻¹ *ᵥ x

/-- Nonnegative gauge from the polarization. -/
def pitch (hot : Bool) (B : Pairing I) (x : I → ℂ) : ℝ :=
  √‖if hot then x ⬝ᵥ (B.Q⁻¹ *ᵥ star x) else star x ⬝ᵥ (B.Q *ᵥ x)‖

/-- Level zero test. -/
def Tone (hot : Bool) (F : Filtration I) (x : I → ℂ) : Prop :=
  if hot then ∀ y ∈ F 1, x ⬝ᵥ y = 0 else x ∈ F 0

variable {B B' : Pairing I} {p : I → ℤ} {F : Filtration I}
    {S : Mat I} {x : I → ℂ} {hot : Bool}

lemma pitch_change (hot : Bool) (u : IsUnit S) (h : Sᴴ * B.Q * S = B'.Q)
    (x : I → ℂ) :
    pitch hot B' (frameCoords hot S x) = pitch hot B x := by
  cases hot
  · obtain ⟨y, rfl⟩ := mat_surj u x
    simp only [pitch, frameCoords, Bool.false_eq_true, ↓reduceIte]
    rw [mulVec_mulVec, mat_inv_mul u, one_mulVec, adjoint_dot,
      mulVec_mulVec, mulVec_mulVec, h]
  · have u' : IsUnit Sᴴ := u.star
    have h' : S * B'.Q⁻¹ * Sᴴ = B.Q⁻¹ := by
      rw [← h, Matrix.mul_inv_rev, ← mul_assoc S, mat_mul_inv u, one_mul,
        Matrix.mul_inv_rev, mul_assoc _ _ Sᴴ, mat_inv_mul u', mul_one]
    simp only [pitch, frameCoords, ↓reduceIte]
    rw [star_vecMul, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h']

open Pairing

-- Generic half for each flag.
private lemma frameRise
    (u : IsUnit S) (h : push S (standardFiltration p) = F) (hx : Tone hot F x)
    (i : I) (hi : if hot then 0 < p i else p i < 0) :
    frameCoords hot S x i = 0 := by
  subst F
  cases hot
  · exact (mem_push_iff u).mp hx i hi
  · change 0 < p i at hi
    have he := hx _ (mulVec_mem_push S (OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame.single_mem_standardFiltration i (by omega)))
    rw [dotProduct_mulVec, dotProduct_single, mul_one] at he
    exact he

open Groups in
lemma Tone.frameCoords_zero (hx : Tone hot F x) (real : star x = x) (s : PolarizedFlagFrame B F p S)
    (a : Antipodal B 0 F) (i : I) (hi : p i ≠ 0) :
    frameCoords hot S x i = 0 := by
  have hc : Tone hot (fun r => conjSub (F r)) x := by
    cases hot
    · apply (mem_conjSub ..).mpr
      rw [real]
      exact hx
    · intro y hy
      have hz := hx _ ((mem_conjSub ..).mp hy)
      have h := congrArg star hz
      rw [star_zero, ← Matrix.star_dotProduct_star, star_star, real, dotProduct_comm] at h
      exact h
  rcases (show (if hot then 0 < p i else p i < 0) ∨
      (if hot then 0 < 0 - p i else 0 - p i < 0) by split <;> omega) with h|h
  · exact frameRise s.isUnit s.push hx i h
  · exact frameRise s.isUnit ((antipodal_iff_conjugateFiltration_eq s).mp a) hc i h

private lemma pitch_standard (hz : ∀ i, p i ≠ 0 → x i = 0) :
    pitch hot (standardPairing p) x = √(∑ i, ‖x i‖ ^ 2) := by
  have hx : standardPairingMatrix p *ᵥ x = x := by
    ext i
    by_cases hi : p i = 0
    · simp [standardPairingMatrix, mulVec_diagonal, hi]
    · simp [standardPairingMatrix, mulVec_diagonal, hz i hi]
  have hy : (standardPairingMatrix p)⁻¹ *ᵥ star x = star x := by
    have hy : standardPairingMatrix p *ᵥ star x = star x := by
      ext i
      by_cases hi : p i = 0
      · simp [standardPairingMatrix, mulVec_diagonal, hi]
      · simp [standardPairingMatrix, mulVec_diagonal, hz i hi]
    rw [Matrix.inv_eq_left_inv (OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame.standardPairingMatrix_sq p)]
    exact hy
  have h : ‖star x ⬝ᵥ x‖ = ∑ i, ‖x i‖ ^ 2 := by
    rw [show star x ⬝ᵥ x = Complex.ofReal (∑ i, ‖x i‖ ^ 2) from by
      simp [dotProduct, Complex.normSq_eq_conj_mul_self.symm, Complex.normSq_eq_norm_sq],
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  simp only [pitch, standardPairing, hx, hy, dotProduct_comm x (star x), ite_self, h]

lemma Tone.frameCoords_bound (hx : Tone hot F x) (real : star x = x) (s : PolarizedFlagFrame B F p S)
    (a : Antipodal B 0 F) (i : I) :
    ‖frameCoords hot S x i‖ ≤ pitch hot B x := by
  rw [← pitch_change (B' := standardPairing p) _ s.isUnit s.diag, pitch_standard (Tone.frameCoords_zero hx real s a)]
  exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (fun j _ => sq_nonneg ‖frameCoords hot S x j‖)
    (Finset.mem_univ i))

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
