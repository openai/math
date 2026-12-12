module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.JLQuatCH

/-!
# Centralizer of a nonscalar 2×2 matrix

No semisimplicity needed. Again the bridge operator handles it.
-/

public section

namespace OAI.NumberTheory.Transcendence.Modularity.CH

open Matrix

variable {R K : Type*} [CommRing R] [Field K]

lemma matrix_bridge_self (x z : M2 R) :
    (matrix R).bridge x x z = ((x*z).trace - x.trace * z.trace) • 1 + z.trace • x := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bridge, matrix_tr, trace_fin_two, mul_apply, Fin.sum_univ_two, one_apply] <;> ring

lemma matrix_commute_iff_ring {x y z : M2 R} (h0 : z.trace = 0) (h1 : (x*z).trace = 1) :
    Commute x y ↔ ∃ a b : R, y = a • 1 + b • x := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hu : (matrix R).bridge x x z = 1 := by rw [matrix_bridge_self]; simp [h0,h1]
    have t := (matrix R).bridge_sub x x z y
    rw [h.eq, sub_self, zero_mul, hu, mul_one, sub_eq_zero] at t
    rw [← t]
    exact (matrix R).bridge_mem x (y * z)
  · rintro ⟨a,b,rfl⟩
    exact ((Commute.one_right x).smul_right a).add_right ((Commute.refl x).smul_right b)

lemma matrix_traceDual {x : M2 K} (hx : ¬∃ c : K, x = c • 1) :
    ∃ z : M2 K, z.trace = 0 ∧ (x*z).trace = 1 := by
  let e : M2 K := single 0 0 1
  have he : e.trace = 1 := by simp [e]
  let c := (x*e).trace
  obtain ⟨z,hz⟩ : ∃ z : M2 K, (x*z).trace ≠ ((c • 1)*z).trace := by
    by_contra! h
    refine hx ⟨c, Matrix.ext fun i j ↦ ?_⟩
    simpa only [trace_mul_single, MulOpposite.op_one, one_smul] using h (single j i 1)
  rw [smul_mul_assoc, one_mul, trace_smul, smul_eq_mul] at hz
  refine ⟨((x*z).trace - c * z.trace)⁻¹ • (z - z.trace • e),
    by simp [trace_smul, he], ?_⟩
  rw [mul_smul_comm, trace_smul, mul_sub, mul_smul_comm, trace_sub, trace_smul,
    smul_eq_mul, smul_eq_mul, mul_comm z.trace]
  exact inv_mul_cancel₀ (sub_ne_zero.mpr hz)

lemma matrix_commute_iff {x y : M2 K} (hx : ¬∃ c : K, x = c • 1) :
    Commute x y ↔ ∃ a b : K, y = a • 1 + b • x := by
  obtain ⟨_,h0,h1⟩ := matrix_traceDual hx
  exact matrix_commute_iff_ring h0 h1

end OAI.NumberTheory.Transcendence.Modularity.CH
