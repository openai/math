module

public import OAI.NumberTheory.Langlands.Witt.Untilt
public import OAI.NumberTheory.Langlands.Witt.Bracket
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Langlands.Witt.Untilt.UntiltClosed

/-! Evaluating brackets at an untilt. -/

public section
namespace OAI.NumberTheory.Langlands.Witt.Untilt

open ArithmeticGeometry.Langlands

variable {p : ℕ} [Fact p.Prime]
variable {K : Type} [NormedField K] [IsUltrametricDist K]
  [CharP K p] [PerfectRing K p] [CompleteSpace K]
variable {ξ : WittVector p (unitBall K)} (hξ : Primitive ξ)
  {x : WittVector p (unitBall K)} {s : ℝ}

theorem deep_eval (hx : x ∈ bracket p K s) : Deep p (eval hξ x) s := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (pRad_pos p s) (norm_p_lt_one hξ)
  obtain ⟨y, hy⟩ := WittVector.dvd_sub_sum x n
  rw [sub_eq_iff_eq_add.mp hy, map_add, map_mul, map_pow, map_natCast, map_sum]
  apply Deep.add
  · apply Deep.mul_of_zero
    · rw [Deep, norm_pow]
      exact hn.le
    · exact deep_zero_iff.mpr (eval hξ y).prop
  · apply deep_sum
    intro i _
    rw [map_mul]
    apply Deep.mul_of_zero
    · rw [Deep, norm_eval_teichmuller]
      exact mem_bracket.mp hx i
    · exact deep_zero_iff.mpr (eval hξ _).prop

theorem deep_eval_iff [IsAlgClosed K] :
    Deep p (eval hξ x) s ↔ ∃ y, x - y * ξ ∈ bracket p K s := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := exists_eval_teichmuller hξ (eval hξ x)
    rw [← ht, Deep, norm_eval_teichmuller] at h
    obtain ⟨y, hy⟩ := (eval_eq_zero hξ (x - WittVector.teichmuller p t)).mp (by
      rw [map_sub, ht, sub_self])
    refine ⟨y, ?_⟩
    rw [mul_comm, ← hy, sub_sub_cancel, teichmuller_mem_bracket]
    exact h
  · rintro ⟨y, hy⟩
    have h := deep_eval hξ hy
    rwa [map_sub, map_mul, eval_self, mul_zero, sub_zero] at h

end OAI.NumberTheory.Langlands.Witt.Untilt
