module

public import OAI.NumberTheory.Langlands.MGL.BasicLemmas

/-!
# Last row orbit
-/

public section

namespace OAI.NumberTheory.Langlands.MGL

open scoped Matrix

variable {n : ℕ} {R : Type} [CommRing R]

lemma eLast_ne_zero [Nontrivial R] (hn : n ≠ 0) : eLast n R ≠ 0 := by
  cases n with
  | zero => contradiction
  | succ n =>
    intro h
    simpa [eLast_succ] using congrFun h (Fin.last n)

lemma vecMul_ne_zero (g : MGL n R) {x : Fin n → R} (hx : x ≠ 0) :
    x ᵥ* g.val ≠ 0 := by
  intro h
  apply hx
  rw [← Matrix.vecMul_one x, ← g.mul_inv, ← Matrix.vecMul_vecMul, h,
    Matrix.zero_vecMul]

lemma lastRow_ne_zero [Nontrivial R] (hn : n ≠ 0) (g : MGL n R) :
    lastRow g ≠ 0 :=
  vecMul_ne_zero g (eLast_ne_zero hn)

lemma lastRow_eq_iff (g h : MGL n R) :
    lastRow g = lastRow h ↔ g * h⁻¹ ∈ mirab n R := by
  rw [mem_mirab]
  constructor
  · intro e
    rw [lastRow_mul, e, ← lastRow_mul, mul_inv_cancel, lastRow_one]
  · intro e
    conv_lhs => rw [← inv_mul_cancel_right g h, lastRow_mul, e]
    rfl

lemma exists_lastRow_of_isUnit {x : Fin n → R} {i : Fin n} (hx : IsUnit (x i)) :
    ∃ g : MGL n R, lastRow g = x := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let A := (1 : Matrix (Fin (n+1)) (Fin (n+1)) R)
    have sum : ∑ k, x k • A k = x := by
      ext
      simp [A, Matrix.one_apply]
    have hd : (A.updateRow i x).det = x i := by
      simpa [sum, show A.det = 1 from Matrix.det_one] using Matrix.det_updateRow_sum A i x
    have hu : IsUnit (A.updateRow i x) := by rwa [Matrix.isUnit_iff_isUnit_det, hd]
    refine ⟨weyl R (Equiv.swap (Fin.last n) i) * hu.unit, ?_⟩
    ext
    rw [lastRow_apply, weyl_mul_apply]
    simp

lemma exists_lastRow {K : Type} [Field K] {x : Fin n → K} (hx : x ≠ 0) :
    ∃ g : MGL n K, lastRow g = x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact exists_lastRow_of_isUnit (isUnit_iff_ne_zero.mpr hi)

end OAI.NumberTheory.Langlands.MGL
