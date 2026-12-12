module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.MovingCoordinates
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.UltraproductFlags
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Tempered adapted bases

The core qr result is in OAI.NumberTheory.Transcendence.PadicSchanuel.RankBounds.Rows. Here an adaptation,
including code, varying universes and orientations, also making
explicit unitary adaptation (we expose the result on individuals,
not just the temperate result on families).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

open Matrix Filter OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

variable {I : Type*} [Fintype I]

open InnerProductSpace in
private lemma orth (d : I → ℤ) (v : I → EuclideanSpace ℂ I) :
    ∃ b : I → EuclideanSpace ℂ I, Orthonormal ℂ b ∧
      ∀ i j, d i < d j → inner ℂ (b i) (v j) = 0 := by
  let e := Fintype.equivFin I
  let key := fun i => toLex (OrderDual.toDual (d i), e i)
  let := LinearOrder.lift' key (fun _ _ h => e.injective (congrArg (Prod.snd ∘ ofLex) h))
  let := LocallyFiniteOrderBot.ofIic I (fun i => {j | j ≤ i}) (by simp)
  have h : Module.finrank ℂ (EuclideanSpace ℂ I) = Fintype.card I := by simp
  let b := gramSchmidtOrthonormalBasis h v
  refine ⟨b, b.orthonormal, fun i j hij => ?_⟩
  apply gramSchmidtOrthonormalBasis_inv_triangular
  change key j < key i
  exact Prod.Lex.lt_iff.mpr (.inl hij)

variable [DecidableEq I]

lemma finrank_push {R : Type*} [Field R] {A : Matrix I I R}
    (ha : IsUnit A) (F : Tape R I) (p : ℤ) :
    Module.finrank R (push A F p) = Module.finrank R (F p) :=
  (A.toLinearEquiv' ha.invertible).finrank_map_eq _

lemma Maps.push_eq {R : Type*} [Field R] {F : Tape R I} {A : Matrix I I R}
    (h : Maps F F A) (ha : IsUnit A) : push A F = F :=
  funext fun p => Submodule.eq_of_le_of_finrank_eq (push_le.mpr h p) (finrank_push ha F p)

lemma Shows.toUnitary {F : Tape ℂ I} {A : Matrix I I ℂ} {d : I → ℤ}
    (hs : Shows F d A) :
    ∃ Q, Shows F d Q ∧ Q⁻¹ = Qᴴ ∧ ∀ i j, ‖Q i j‖ ≤ 1 := by
  obtain ⟨b, unit, ortho⟩ := orth d (fun j => WithLp.toLp 2 (A.col j))
  let Q : Matrix I I ℂ := of fun i j => b j i
  have hinv : Qᴴ * Q = 1 := by
    ext i j
    simpa [mul_apply, one_apply, PiLp.inner_apply, mul_comm, Q] using
      orthonormal_iff_ite.mp unit i j
  have qu : IsUnit Q := .of_mul_eq_one_right _ hinv
  have tri : ShiftGE d d 0 (Qᴴ * A) := by
    intro i j h
    simpa [PiLp.inner_apply, mul_comm, mul_apply, Q] using ortho i j (sub_neg.mp h)
  have invQ := inv_eq_left_inv hinv
  have qu' : IsUnit Qᴴ := isUnit_iff_exists_inv.mpr ⟨_,hinv⟩
  have h := (maps_std.mpr tri).push_eq (qu'.mul hs.unit)
  rw [push_mul, hs.eq, ← invQ] at h
  exact ⟨Q, ⟨qu, by rw [← h, push_right qu]⟩, invQ, fun i j =>
    (PiLp.norm_apply_le ..).trans_eq (unit.1 _)⟩

variable {N : ℕ} {Ω : Type*} {u : Ultrafilter Ω} {F : Tape (UltraGerm u ℂ) I}

lemma Fits.unitary {F : Tape ℂ I} (h : Fits N F) :
    ∃ d Q, Shows F d Q ∧ Q⁻¹ = Qᴴ ∧ ∀ i j, ‖Q i j‖ ≤ 1 := by
  obtain ⟨_,_,hs⟩ := exists_shows h.finite
  exact ⟨_, hs.toUnitary⟩

lemma Fits.temper (h : Fits N F) (r : LogScale u) :
    ∃ d A, Shows F d A ∧ r.All .sub A ∧ r.All .sub A⁻¹ := by
  obtain ⟨G, rfl, hg⟩ := exists_fuse h
  choose d Q hs invQ bd using fun ω => (hg ω).unitary
  obtain ⟨e, -, he⟩ := freeze_degree (u := u)
    (.of_forall fun ω => (hs ω).fits_iff.mp (hg ω))
  refine ⟨e, matrixGerm u Q, fuse_shows ?_, ?_, ?_⟩
  · exact he.mono fun ω hω => hω ▸ hs ω
  · exact fun i j => r.sub_of_bounded 1 (.of_forall fun ω => bd ω i j)
  · rw [← flicker_inv]
    intro i j
    rw [matrixGerm_apply]
    refine r.sub_of_bounded 1 (.of_forall fun ω => ?_)
    rw [invQ, conjTranspose_apply, norm_star]
    exact bd ω j i

lemma Fits.dressed (h : Fits N F) (K : LogScale u) (w : I → ℤ) :
    ∃ d A, Shows F d A ∧ K.log.All .sub ((tilt K w)⁻¹ * A) ∧
      K.log.All .sub (A⁻¹ * tilt K w) := by
  have hu := tilt_unit K w
  obtain ⟨d, B, hs, h₁, h₂⟩ := (h.push (isUnit_iff_exists_inv.mpr ⟨_, matL hu⟩)).temper K.log
  have hs := hs.push hu
  rw [push_right hu] at hs
  exact ⟨_,_, hs, by rwa [← Matrix.mul_assoc, matL hu, one_mul],
    by rwa [Matrix.mul_inv_rev, Matrix.mul_assoc, matL hu, mul_one]⟩

lemma Fits.joint_self (h : Fits N F) {K : LogScale u} {w : I → ℤ} {ξ : Splits} {r : Fin 3} :
    Joint K ξ r w F F := by
  obtain ⟨d, B, hs, h₁, h₂⟩ := h.dressed K w
  exact ⟨_,_,_, hs, hs, Thin.of_sub h₁, Thin.of_sub h₂⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
