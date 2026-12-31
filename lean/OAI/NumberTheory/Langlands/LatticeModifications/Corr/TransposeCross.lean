module

public import OAI.NumberTheory.Langlands.LatticeModifications.CrossLaws

/-!
# Transposing the crossing correspondence
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Corr

open Set CategoryTheory AG Space Step

variable {n : ℕ} {E : Type}
  (A : List (Step n E)) (x y : Step n E) (B : List (Step n E))

private lemma twice (a : Idxs (A ++ x::y::B)) :
    swapIdx A y x B (swapIdx A x y B a) = a := by
  obtain ⟨⟨a,c⟩,rfl⟩ := (Idxs.join A (x::y::B)).surjective a
  obtain ⟨⟨ij,b⟩,rfl⟩ := (Idxs.join [x,y] B).surjective c
  obtain ⟨⟨i,j⟩,rfl⟩ := (Idxs.join [x] [y]).surjective ij
  rw [swapIdx_join, swap2_join, swapIdx_join, swap2_join]

lemma total_swapIdx {R : Type*} [CommRing R] (w : E → Fin n → R)
    (a : Idxs (A ++ x::y::B)) :
    Fix.total w (swapIdx A x y B a) = Fix.total w a := by
  obtain ⟨⟨a,c⟩,rfl⟩ := (Idxs.join A (x::y::B)).surjective a
  obtain ⟨⟨ij,b⟩,rfl⟩ := (Idxs.join [x,y] B).surjective c
  obtain ⟨⟨i,j⟩,rfl⟩ := (Idxs.join [x] [y]).surjective ij
  rw [swapIdx_join, swap2_join]
  simp only [Fix.total_join]
  rw [mul_comm (Fix.total w i)]

variable {x y} {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  [BM (Space k)] [Biv (Space k)]
  [CorrMatrix p k n E] [Crossing p k n E] [ChainOrientation p k n E]
  [CorrMatrixLaws p k n E] [CrossingLaws p k n E]
  [ChainOrientationLaws p k n E] [PairProper p k n E]

lemma transpose_cross (hx : x.rank = 1) (hy : y.rank = 1) :
    transpose (cross p k A x y B) = cross p k A y x B := by
  have hd := cross_degree (p := p) (k := k) A B hx hy
  refine CorrMatrixLaws.inj ?_ (cross_degree A B hy hx) ?_
  · have e : wordDim (A ++ x::y::B) = wordDim (A ++ y::x::B) :=
      ((List.Perm.swap y x B).append_left A).map Step.dim |>.sum_eq
    simpa [e] using transpose_degree hd
  ext a b
  rw [loc_transpose hd, loc_cross _ _ hx hy, loc_cross _ _ hy hx]
  by_cases h : b = swapIdx A x y B a
  · rw [ite_eq_left h, h, twice, ite_eq_left rfl, one_mul, total_swapIdx,
      div_self (Fix.total_ne_zero (Fix.z_injective _) _)]
  · have g : a ≠ swapIdx A y x B b := by rintro rfl; rw [twice] at h; contradiction
    rw [ite_eq_right h, ite_eq_right g, zero_mul, zero_div]

end OAI.NumberTheory.Langlands.LatticeModifications.Corr
