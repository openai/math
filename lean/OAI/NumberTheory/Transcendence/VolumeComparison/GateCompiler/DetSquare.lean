module

public import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.Comparison

/-!
# Propagation of determinant-square certificates

Shared part of Skip.PassportProof and Cedar.Audit; cf. Spot/Free
and TensorSeries.Arrow. Sign accounting prior to evaluation; evaluation
in any complete-valued extension, on the absolute-convergence
subring. (Cf. also Jet.Volt for ordinary convergence,
ultrametric.)
-/

public section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.DetSquare

open OAI.NumberTheory.Transcendence.Schanuel.Presentation PeriodBounds Matrix

variable {ι J K : Type} [Field K]

lemma sign_sq {R : Type} [CommRing R] (s : ℤˣ) :
    ((s : ℤ) : R) ^ 2 = 1 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp

lemma through {X : Reg ι} (i : ι) (s : Script (Fleet J K) X)
    (h : s.All fun _ g => (g i).val.det ^ 2 = 1) :
    (s.fleet i).val.det ^ 2 = 1 := by
  induction s with
  | leaf => exact h
  | perm =>
    rw [Script.fleet_perm, glPerm_val, Equiv.det_pmat]
    exact sign_sq _
  | seq _ _ a b =>
    rw [Script.fleet_seq, Units.val_mul, det_mul, mul_pow, a h.1, b h.2, one_mul]
  | tensor _ _ a b =>
    rw [Script.fleet_tensor, Groups.glTens_val, det_kronecker, mul_pow]
    rw [pow_right_comm, a h.1, one_pow, one_mul, pow_right_comm, b h.2, one_pow]
  | reindex _ _ a =>
    rw [Script.fleet_reindex, Groups.glReindex_val, det_reindex_self, a h]

open Puiseux in
lemma evaluate [Fintype J] {X : Type} [Fintype X] [DecidableEq X]
    {F : Type} [NormedField F] [CompleteSpace F]
    {σ : K →+* F} {z : J → F} {M : Matrix X X (Puiseux J K)}
    (h : M.det ^ 2 = 1) (m : AbsoluteM σ z M) :
    ‖(evalM σ z M).det‖ = 1 := by
  let R := absoluteRing σ z
  let g : Matrix X X R := of fun i j => ⟨M i j, m i j⟩
  have hb : g.det ^ 2 = 1 := by
    apply R.subtype_injective
    rw [map_pow, RingHom.map_det, map_one]
    exact h
  have hs : (evalM σ z M).det ^ 2 = 1 := by
    have h' := congrArg (evalRingHom σ z) hb
    rw [map_pow, RingHom.map_det, map_one] at h'
    exact h'
  rcases sq_eq_one_iff.mp hs with e | e <;> simp [e]

end OAI.NumberTheory.Transcendence.VolumeComparison.DetSquare
