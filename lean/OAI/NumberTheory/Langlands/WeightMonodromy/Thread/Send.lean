module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.ConnectSheet
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Over
public import OAI.NumberTheory.Langlands.Tensor.ForkMk

/-! # Matrix actions on port sheets -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open Bose Tensor

open Matrix Kronecker Classical

variable {K I J L P : Type} [Field K]

/-- Apply matrix to sheet values. -/
def send [Fintype I] (M : Matrix J I K) (x : Sheet Space (I → K)) :=
  x.map M.mulVec

section

variable [Fintype I]

lemma support_send (M : Matrix J I K) (x : Sheet Space (I → K)) :
    (send M x).support = x.support := Sheet.support_map ..

lemma send_one [DecidableEq I] (x : Sheet Space (I → K)) : send 1 x = x := by
  rw [send,show (1 : Matrix I I K).mulVec = id from funext (one_mulVec), Sheet.map_id]

lemma send_mul [Fintype J] (N : Matrix L J K) (M : Matrix J I K)
    (x : Sheet Space (I → K)) :
    send (N * M) x = send N (send M x) := by
  simp [send, Sheet.map_map, mulVec_mulVec]

lemma send_shift (M : Matrix J I K) (x : Sheet Space (I → K)) (c : ℝ) :
    send M (x.shift c) = (send M x).shift c :=
  Sheet.map_shift ..

lemma connect_send [Fintype J] (M : Matrix J I K) (x : Sheet Space (I → K))
    (y : Sheet Space (J → K)) (r : ℝ) :
    connect r (send M x) y = connect r x (send Mᵀ y) :=
  connect_map ..

lemma mulVec_wire_T (f : J → I) (v : I → K) : (wire K f)ᵀ *ᵥ v = v ∘ f := by
  funext j; simp [wire_apply, mulVec, dotProduct]

lemma mulVec_wire (e : I ≃ J) (v : I → K) : wire K e *ᵥ v = v ∘ e.symm := by
  have h := mulVec_wire_T e.symm v
  rwa [wire_symm,transpose_transpose] at h

lemma send_inl (x : Sheet Space (I → K)) :
    send (wire K (Sum.inl : I → I ⊕ J)) x = x.map fun v => Sum.elim v 0 := by
  apply Sheet.map_congr
  intro v _
  funext i; cases i <;> simp [wire_apply, mulVec, dotProduct]

lemma send_inr (x : Sheet Space (I → K)) :
    send (wire K (Sum.inr : I → J ⊕ I)) x = x.map fun v => Sum.elim (0 : J → K) v := by
  apply Sheet.map_congr
  intro v _
  funext i; cases i <;> simp [wire_apply, mulVec, dotProduct]

variable [Fintype J]

lemma mulVec_kron (M : Matrix L I K) (N : Matrix P J K) (v : I → K) (w : J → K) :
    (M ⊗ₖ N) *ᵥ vprod v w = vprod (M *ᵥ v) (N *ᵥ w) := by
  funext ⟨l,p⟩
  unfold mulVec dotProduct vprod
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _ => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => mul_mul_mul_comm ..))

lemma send_outer (M : Matrix L I K) (N : Matrix P J K)
    (x : Sheet Space (I → K)) (y : Sheet Space (J → K)) :
    send (M ⊗ₖ N) (outer x y) = outer (send M x) (send N y) := by
  simp [send,outer, Sheet.map_zipWith, Sheet.zipWith_map_left, Sheet.zipWith_map_right, mulVec_kron]

lemma send_forkSum (M : Matrix L I K) (N : Matrix P J K)
    (s : Finset Space) (x : Sheet Space (I → K)) (y : Sheet Space (J → K)) :
    send (Matrix.fromBlocks M 0 0 N) (forkSum s x y) =
      forkSum s (send M x) (send N y) := by
  simp only [send,forkSum,Sheet.map_fork,Sheet.map_map]
  congr 2 <;> funext v <;> simp [Matrix.fromBlocks_mulVec]

end

section Structural

variable [Fintype I]

lemma label_unit :
    label (K := K) (0 : Space) (id : Unit → Unit) = Sheet.singleton 1 := by
  apply Sheet.reindex (.refl _)
  · intro _ _ _
    exact iff_of_true trivial (fun _ => Subsingleton.elim ..)
  · exact fun _ => rfl
  · intro u; funext v; simp

lemma send_mul_one (x : Sheet Space (I → K)) :
    send (wire K (Equiv.prodPUnit I)) (outer x (label 0 (id : Unit → Unit))) = x := by
  rw [label_unit,outer,Sheet.zipWith_singleton,send,Sheet.map_map]
  refine (Sheet.map_congr x ?_).trans x.map_id
  intro v _; funext i
  rw [mulVec_wire]
  exact mul_one _

lemma send_one_mul (x : Sheet Space (I → K)) :
    send (wire K (Equiv.punitProd I)) (outer (label 0 (id : Unit → Unit)) x) = x := by
  rw [label_unit,outer,Sheet.singleton_zipWith,send,Sheet.map_map]
  refine (Sheet.map_congr x ?_).trans x.map_id
  intro v _; funext i
  rw [mulVec_wire]
  exact one_mul _

lemma send_comm [Fintype J] (x : Sheet Space (I → K)) (y : Sheet Space (J → K)) :
    send (wire K (Equiv.prodComm I J)) (outer x y) = outer y x := by
  rw [outer,send,Sheet.map_zipWith, Sheet.zipWith_comm]
  refine Sheet.zipWith_congr _ _ (fun _ _ _ _ => ?_)
  rw [mulVec_wire]
  funext _
  exact mul_comm ..

lemma send_assoc [Fintype J] [Fintype L]
    (x : Sheet Space (I → K)) (y : Sheet Space (J → K)) (z : Sheet Space (L → K)) :
    send (wire K (Equiv.prodAssoc I J L)) (outer (outer x y) z) = outer x (outer y z) := by
  rw [send,outer,Sheet.map_zipWith]
  refine Sheet.zipWith_assoc_of x y z (fun _ _ _ => ?_)
  rw [mulVec_wire]
  funext _
  exact mul_assoc ..

end Structural

lemma support_forkSum {s : Finset Space} (hs : s.Nonempty)
    {x : Sheet Space (I → K)} {y : Sheet Space (J → K)}
    (hx : x.support ⊆ s) (hy : y.support ⊆ s) :
    (forkSum s x y).support ⊆ s :=
  Sheet.support_fork hs (by simpa) (by simpa)

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
