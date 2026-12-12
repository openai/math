module

public import OAI.NumberTheory.Transcendence.Schanuel.Specialization.Profiles
public import OAI.NumberTheory.Transcendence.Shared.Matrix.BlockDiagonal
import OAI.NumberTheory.Transcendence.Shared.Matrix.ShiftMore

/-!
# Block inclusions and projections for framed filtrations

The block matrices for a direct sum commute with transport. The frame conditions on each
summand give the corresponding maps of profiles along inclusions and projections.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization.Slices

open Matrix MovingFlags

variable {I D : Type} [DecidableEq I] [DecidableEq D]
variable {R S : Type*} [CommRing R] [CommRing S]

def inject (I : Type) [DecidableEq I] (d : D) : Matrix (I × D) I R :=
  of fun x i => if x = (i, d) then 1 else 0

def project (I : Type) [DecidableEq I] (d : D) : Matrix I (I × D) R :=
  (inject I d)ᵀ

lemma map_inject (f : R →+* S) (d : D) :
    (inject I d).map f = inject I d := by
  ext x i
  simp [inject, apply_ite f]

lemma map_project (f : R →+* S) (d : D) :
    (project I d).map f = project I d :=
  congrArg transpose (map_inject f d)

lemma cast_inject (d : D) :
    (inject I d).map (Int.cast (R := R)) = inject I d := map_inject (Int.castRingHom R) d

lemma cast_project (d : D) :
    (project I d).map (Int.cast (R := R)) = project I d := map_project (Int.castRingHom R) d

variable [Fintype I] [Fintype D]

lemma total :
    ∑ d : D, inject I d * project I d = (1 : Matrix (I × D) _ R) := by
  ext ⟨i, d⟩ ⟨j, e⟩
  simp [Matrix.sum_apply, mul_apply, one_apply, project, inject, ite_and]

lemma with_inject (A : D → Matrix I I R) (d) :
    blockDiagonal A * inject I d = inject I d * A d := by
  ext ⟨i, e⟩ j
  rw [mul_apply, mul_apply]
  simp [inject, blockDiagonal_apply, ite_and]
  by_cases h : e = d <;> simp only [h, ↓reduceIte]

lemma with_project (A : D → Matrix I I R) (d) :
    A d * project I d = project I d * blockDiagonal A := by
  apply transpose_injective
  rw [transpose_mul, transpose_mul, project, transpose_transpose, blockDiagonal_transpose]
  exact (with_inject (fun i => (A i)ᵀ) d).symm

lemma tx_inject (A : D → GL I R) (d) :
    (glBlockDiagonal A).val * (inject I d).map Int.cast =
      (inject I d).map Int.cast * (A d).val := by
  rw [cast_inject]
  exact with_inject (fun i => (A i).val) d

lemma tx_project (A : D → GL I R) (d) :
    (A d).val * (project I d).map Int.cast =
      (project I d).map Int.cast * (glBlockDiagonal A).val := by
  rw [cast_project]
  exact with_project (fun i => (A i).val) d

section frame

/-- The frame `H` slices into frames `F d`. -/
structure Pieces (H : Frame (I × D) R) (F : D → Frame I R) : Prop where
  degree (i d) : H.degree (i, d) = (F d).degree i
  mat : H.mat = blockDiagonal fun d => (F d).mat

variable {H : Frame (I × D) R} {F : D → Frame I R}

lemma Pieces.inject_arrow (h : Pieces H F) (d : D) :
    (F d).Arrow H (inject I d) := by
  have he : H.mat * inject I d = inject I d * (F d).mat :=
    h.mat.symm ▸ with_inject (fun i => (F i).mat) d
  unfold Frame.Arrow Frame.Twist
  rw [Matrix.mul_assoc, ← he, ← Matrix.mul_assoc, Frame.coor_mul_mat, Matrix.one_mul]
  intro x i hxi
  apply ite_eq_right
  rintro rfl
  simp only [h.degree] at hxi
  omega

lemma Pieces.project_arrow (h : Pieces H F) (d : D) :
    H.Arrow (F d) (project I d) := by
  have he : (F d).mat * project I d = project I d * H.mat :=
    h.mat.symm ▸ with_project (fun i => (F i).mat) d
  unfold Frame.Arrow Frame.Twist
  rw [Matrix.mul_assoc, ← he, ← Matrix.mul_assoc, Frame.coor_mul_mat, Matrix.one_mul]
  intro i x hix
  apply ite_eq_right
  rintro rfl
  simp only [h.degree] at hix
  omega

end frame

variable {ι : Type} {u : Ultrafilter ι} {K T : LogScale u}
variable {H : Frame (I × D) ℂ} {F : D → Frame I ℂ}
variable {B : Arc (I × D)} {A : D → Arc I}

open Variation

private lemma alongArc_arrow {J : Type} [Fintype J] [DecidableEq J]
    {F : Frame I ℂ} {G : Frame J ℂ} {A : Arc I} {B : Arc J} {M : Matrix J I ℤ}
    {z : ι → ℂ}
    (hw : PreservesWeights F.degree G.degree M)
    (hd : F.Arrow G (M.map Int.cast))
    (ha : ∀ v, (A.atPt v).Arrow (B.atPt v) (M.map Int.cast)) :
    (alongArc u F A z).Arrow K T (alongArc u G B z) (M.map (constGerm u)) := by
  have he : (M.map (constGerm u)).map (glow u) =
      (M.map Int.cast).map (constGerm u) :=
    Matrix.ext fun i j => germMap_constGerm u _ (M i j)
  refine Profile.Arrow.strict (LogScale.All.constGerm _) (hw.map _) ?_ ?_
  · rw [he]
    exact arrow_trail A B z (fun _ => M.map Int.cast) (.of_forall fun i => ha _)
  · simp only [he, alongArc, ofFrames, Frame.Arrow, ← Frame.map_twist]
    exact hd.map _

lemma inject_alongArc (h : Pieces H F) (g : ∀ z, Pieces (B.atPt z) (fun d => (A d).atPt z))
    (z : ι → ℂ) (d : D) :
    (alongArc u (F d) (A d) z).Arrow K T (alongArc u H B z)
      ((inject (R := ℤ) I d).map (constGerm u)) := by
  apply alongArc_arrow
  · intro a b hab
    apply ite_eq_right
    rintro rfl
    simp [h.degree] at hab
  · rw [cast_inject]
    exact h.inject_arrow d
  · intro v
    rw [cast_inject]
    exact (g v).inject_arrow d

lemma project_alongArc (h : Pieces H F) (g : ∀ z, Pieces (B.atPt z) (fun d => (A d).atPt z))
    (z : ι → ℂ) (d : D) :
    (alongArc u H B z).Arrow K T (alongArc u (F d) (A d) z)
      ((project (R := ℤ) I d).map (constGerm u)) := by
  apply alongArc_arrow
  · intro a b hab
    apply ite_eq_right
    rintro rfl
    simp [h.degree] at hab
  · rw [cast_project]
    exact h.project_arrow d
  · intro v
    rw [cast_project]
    exact (g v).project_arrow d

end OAI.NumberTheory.Transcendence.Schanuel.Specialization.Slices
