module

public import OAI.NumberTheory.Transcendence.MatrixApprox.Height
import OAI.NumberTheory.Transcendence.MatrixApprox.Factor

/-!
# Adding a spectator register to a matrix

A matrix `M` on one register acts on a larger register split by `e`, using
the identity on the second factor (the spectator). We record estimates in
the form we will use them, including that this does not raise the joint
affine height and that it preserves relative rank losses.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Drive

open Matrix MatrixApprox

variable {R X S T : Type*} [DecidableEq S] (e : T ≃ X × S)

def withSpectator [Zero R] (M : Matrix X X R) : Matrix T T R :=
  (blockDiagonal (fun _ => M)).submatrix e e

lemma withSpectator_apply [Zero R] (M : Matrix X X R) (i j) :
    withSpectator e M i j = if (e i).2 = (e j).2 then M (e i).1 (e j).1 else 0 :=
  blockDiagonal_apply (fun _ => M) (e i) (e j)

lemma withSpectator_map [Zero R] {R' : Type*} [Zero R']
    (M : Matrix X X R) (f : R → R') (hf : f 0 = 0) :
    (withSpectator e M).map f = withSpectator e (M.map f) := by
  ext
  simp only [Matrix.map_apply, withSpectator_apply, apply_ite f, hf]

lemma withSpectator_height [Field R] [CharZero R] [Algebra.IsAlgebraic ℚ R]
    {A : Type*} {M : A → Matrix X X R} {H : ℝ} (h : MatHeight H M) :
    MatHeight H (fun a => withSpectator e (M a)) := by
  apply h.restrict
  intro a i j
  rw [withSpectator_apply]
  split
  · exact fun _ => ⟨_, _, _, rfl⟩
  · simp

variable [NormedField R] {M N : Matrix X X R} {b p : ℝ}

lemma withSpectator_ref (h : MatSmall p (M - N)) :
    MatSmall p (withSpectator e M - withSpectator e N) := by
  intro i j
  rw [Matrix.sub_apply, withSpectator_apply, withSpectator_apply]
  split
  · exact h _ _
  · simp only [sub_self, norm_zero]
    positivity

lemma withSpectator_loc [Fintype X] [Fintype S] [Fintype T]
    (h : Near (Fintype.card X / b) p M N) :
    Near (Fintype.card T / b) p (withSpectator e M) (withSpectator e N) := by
  rw [Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul, mul_comm, mul_div_assoc]
  simpa only [withSpectator, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    (Near.blockDiagonal (fun _ : S => h)).submatrix e e

end OAI.NumberTheory.Transcendence.Drive
