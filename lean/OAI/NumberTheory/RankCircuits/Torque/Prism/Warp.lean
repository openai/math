module

public import OAI.NumberTheory.RankCircuits.Torque.Prism.Matrix

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Prism

open Matrix Pas

variable {S : Type*}

def cross (b : Port S Bool) (i j : Bool) : Matrix S S ℤ :=
  b.infM (single i j 1)

section

variable (b : Port S Bool)

lemma cross_ne {i j s t} (h : cross b i j s t ≠ 0) :
    b.Fiber s t ∧ b.get s = i ∧ b.get t = j ∧ cross b i j s t = 1 := by
  unfold cross Port.infM at *
  have f := b.fiber_of_vary_ne _ h
  rw [b.vary_of_fiber _ f, single_apply] at *
  split at h
  · rename_i p
    exact ⟨f, p.1.symm, p.2.symm, ite_eq_left p⟩
  · contradiction

lemma cross_diag [DecidableEq S] (i) :
    cross b i i = diagonal (fun s => if b.get s = i then 1 else 0) := by
  unfold cross Port.infM
  rw [show single i i (1:ℤ) = diagonal (fun j => if j=i then 1 else 0) from ?_]
  · exact b.vary_diagonal _
  · ext u v
    cases i <;> cases u <;> cases v <;> rfl

lemma cross_sum [DecidableEq S] :
    cross b false false + cross b true true = 1 := by
  unfold cross Port.infM
  rw [← b.vary_add, show single false false (1:ℤ) + single true true 1 = 1 from ?_, b.vary_one]
  ext u v
  cases u <;> cases v <;> rfl


variable [Fintype S]

lemma cross_mul (i j k l) :
    cross b i j * cross b k l = if j=k then cross b i l else 0 := by
  rw [cross, cross, ← b.infM_mul]
  split
  · subst k
    rw [single_mul_single_same, one_mul]
    rfl
  · rename_i ne
    rw [single_mul_single_of_ne _ _ _ _ ne]
    exact b.vary_zero

lemma cross_mulVec (i j) (v : S → ℤ) (s : S) :
    (cross b i j *ᵥ v) s = if b.get s = i then v (b.put s j) else 0 := by
  rw [cross, Port.infM, b.vary_mulVec]
  simp only [single_apply]
  rw [Finset.sum_eq_single j]
  · simp [eq_comm (a := i)]
  · intro a _ ne
    rw [ite_eq_right (fun p => ne p.2.symm), zero_mul]
  · simp

lemma cross_mul_apply (i j) (M : Matrix S S ℤ) (s t) :
    (cross b i j * M) s t = if b.get s = i then M (b.put s j) t else 0 :=
  cross_mulVec b i j (M · t) s

end


namespace Rail

variable {m : ℕ} (R : Rail S m)

def warp : Matrix S S ℤ :=
  R.page.vary (fun s => shiftM m (R.gap s))

variable [Fintype S]

lemma warp_cross (i j) : R.warp * cross R.bit i j = cross R.bit i j * R.warp :=
  R.orth.symm.vary_comm (by intro s b; simp) (Port.free_const _)

lemma warp_encode (s t) (ht : R.bit.get t = false) :
    (R.warp * R.encode) (R.bit.put s false) t = R.encode (R.bit.put s true) t := by
  change (R.warp *ᵥ (R.encode · t)) (R.bit.put s false) = _
  rw [warp, R.page.vary_mulVec, put_bit, put_bit]
  simp only [put_page, bit_put, Port.put_put, shiftM_apply, page_put, gap_put]
  by_cases f : R.strip.Fiber s t
  · have ef a := R.encode_eq ((R.strip.fiber_put s a).symm.trans f)
    simp_rw [ef, node_put, twinZ_false, twinZ_true]
    have h : (R.index t).val < m := by
      rw [index, get_eq, ht, ← fstRow, val_fstRow]
      exact (R.page.get t).isLt
    exact ((isMahler_choose (R.index t)).mono h).interp_int _
  · have ef a : R.encode (R.strip.put s a) t = 0 := by
      by_contra nz
      exact f ((R.strip.fiber_put ..).trans (R.encode_fiber nz))
    simp [ef]


lemma warp_identity (i) :
    R.warp * cross R.bit i false * R.encode * cross R.bit false false =
      cross R.bit i true * R.encode * cross R.bit false false := by
  classical
  rw [warp_cross, Matrix.mul_assoc (cross R.bit i false), cross_diag]
  ext s t
  rw [mul_diagonal, mul_diagonal, cross_mul_apply, cross_mul_apply]
  by_cases h : R.bit.get t = false
  · rw [warp_encode R _ _ h]
  · simp [h]

end Rail
end OAI.NumberTheory.RankCircuits.Prism
