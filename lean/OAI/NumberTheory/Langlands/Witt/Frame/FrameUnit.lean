module

public import OAI.NumberTheory.Langlands.Witt.Frame

import Mathlib.RingTheory.Nilpotent.Basic

/-! # Units in the frame ring -/

public section

namespace OAI.NumberTheory.Langlands.Witt.Frame

open ArithmeticGeometry.Langlands

variable {p : ℕ} [Fact p.Prime]
  {K : Type*} [NormedCommRing K] [IsUltrametricDist K] [NormOneClass K]
  [NormPowClass K] [CharP K p] [PerfectRing K p]
  {x y : Frame p K} {s : ℝ}

lemma p_isUnit : IsUnit (p : Frame p K) := by
  rw [← map_natCast (of (p := p) (R := K))]
  exact Laurent.isUnit_p.map _

lemma isUnit_of_eval (h : ∀ t, IsUnit (eval t x)) : IsUnit x := by
  let b (t : ℝ) := ((h t).unit⁻¹).val
  have hb (t) : eval t x * b t = 1 := (h t).unit.mul_inv
  obtain ⟨z, hz⟩ := exists_eval b (by
    intro s t le
    apply (h s).mul_left_cancel
    rw [hb, ← factor_eval le, ← map_mul, hb, map_one])
  have : x * z = 1 := ext_eval (fun t => by rw [map_mul, map_one, hz, hb])
  exact ⟨⟨x, z, this, mul_comm _ _ |>.trans this⟩, rfl⟩

lemma eval_nilpotent (hs : 0 < s) (hx : x ∈ ideal p K s) (t) :
    IsNilpotent (eval t x) := by
  have h (n : ℕ) : x ^ (n+1) ∈ ideal p K (n • s + s) := by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [pow_succ, succ_nsmul]
      exact mul_mem_ideal ih hx

  obtain ⟨n, hn⟩ := Archimedean.arch t hs
  refine ⟨n+1, ?_⟩
  rw [← map_pow, ← mem_ideal]
  exact ideal_anti (hn.trans (le_add_of_nonneg_right hs.le)) (h n)

lemma isUnit_of_sub_mem (hs : 0 < s) (h : x-y ∈ ideal p K s) (hy : IsUnit y) :
    IsUnit x := by
  apply isUnit_of_eval
  intro t
  rw [← sub_add_cancel x y, map_add]
  exact (eval_nilpotent hs h t).isUnit_add_right_of_commute (hy.map _) (.all ..)

lemma teichmuller_small {q : unitBall K} (hq : ‖q‖ < 1) :
    ∃ s : ℝ, 0 < s ∧ WittVector.teichmuller p q ∈ Witt.bracket p K s := by
  obtain ⟨r, l, u⟩ := exists_between hq
  obtain ⟨s, e⟩ := exists_pRad_eq p (lt_of_le_of_lt (norm_nonneg q) l)
  refine ⟨s, ?_, teichmuller_mem_bracket.mpr ?_⟩
  · by_contra! hs
    have := (pRad_strictAnti p).antitone hs
    rw [pRad_zero, e] at this
    exact u.not_ge this
  · rw [Deep, e]
    exact l.le

end OAI.NumberTheory.Langlands.Witt.Frame
