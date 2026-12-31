module

public import OAI.NumberTheory.Langlands.OC.StdDiag
public import Mathlib.Analysis.Normed.Field.Basic

/-!
Entrywise contractive matrix factorizations implying `StdDiag`.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC


variable {m n p q K : Type} [Fintype p] [Fintype q] [NormedField K]

@[expose]
def ThinFactor (A : Matrix m n K) (B : Matrix p q K) : Prop :=
  ∃ S : Matrix m p K, ∃ T : Matrix q n K,
    (∀ i j, ‖S i j‖ ≤ 1) ∧ (∀ i j, ‖T i j‖ ≤ 1) ∧ A = S * B * T

theorem ThinFactor.map {A : Matrix m n K} {B : Matrix p q K} (h : ThinFactor A B)
    {L : Type} [NormedField L] (e : K ≃+* L) (he : ∀ x, ‖e x‖ = ‖x‖) :
    ThinFactor (A.map e) (B.map e) := by
  obtain ⟨S,T,u,v,rfl⟩ := h
  refine ⟨S.map e, T.map e, fun i j ↦ (he _).trans_le (u i j),
    fun i j ↦ (he _).trans_le (v i j), ?_⟩
  rw [Matrix.map_mul, Matrix.map_mul]

variable {s : Scale} {X Y Z W : Space s}

private theorem atMost {A : Mat X Y K} (h : ∀ i y x, ‖A i y x‖ ≤ 1) : A.AtMost 0 :=
  fun _ hr ↦ Eventually.of_forall fun i y x ↦ (h i y x).trans
    (Real.one_le_exp (mul_nonneg hr.le (Nat.cast_nonneg _)))

private theorem assemble {A : Mat X Y K} {B : Mat Z W K} (h : ∀ i, ThinFactor (A i) (B i)) :
    ∃ a b, Mat.AtMost a 0 ∧ Mat.AtMost b 0 ∧ A = a.seq (B.seq b) := by
  choose S T u v e using h
  exact ⟨T, S, atMost v, atMost u, funext e⟩

theorem StdDiag.ofThin {A : Mat X Y K} {d : Rods Z K} (g : X.grade = Z.grade)
    (h : ∀ i, ThinFactor (A i) (Rods.diag d i) ∧ ThinFactor (Rods.diag d i) (A i)) :
    StdDiag A d :=
  ⟨g, assemble (fun i ↦ (h i).1), assemble (fun i ↦ (h i).2)⟩

theorem Rods.diag_coord (d : Rods Z K) (i) [DecidableEq (Z.basis i)] :
    Rods.diag d i = Matrix.diagonal (d i) := by
  ext; rw [Rods.diag_apply, Matrix.diagonal_apply]
  congr

end OAI.NumberTheory.Langlands.OC
