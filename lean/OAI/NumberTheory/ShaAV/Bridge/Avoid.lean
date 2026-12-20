module
public import OAI.NumberTheory.ShaAV.Bridge.Cycl

/-!
# Hyperplane avoidance by a root of unity

A finite tuple over a local field: to avoid introducing any loss on
contraction with a linear form, one may choose distinct powers of
a root of unity as coefficients, provided its reduction has high
enough order (depending on the tuple).
-/

@[expose] public section
noncomputable section

namespace SAV.Bridge

open OAI.NumberTheory.RankCircuits Polynomial

variable {ι : Type*} [Fintype ι] {q : Nat.Primes} (a : ι → ℕ)

private lemma avoid_red (ha : Function.Injective a) (c : ι → cpRes q)
    {j : ι} (hj : c j ≠ 0) :
    ∃ N : ℕ, ∀ z : cpRes q, N < orderOf z → (∑ i, z ^ a i * c i) ≠ 0 := by
  classical
  let p := ∑ i, X ^ a i * C (c i)
  have hp : p ≠ 0 := by
    intro h
    replace h := congrArg (fun p => coeff p (a j)) h
    simp [p, coeff_X_pow, ha.eq_iff, hj] at h
  exact ⟨p.roots.toFinset.sup orderOf, fun z ho hz =>
    ho.not_ge (Finset.le_sup (f := orderOf)
      (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (by simpa only [IsRoot, p, eval_finsetSum, eval_mul,
        eval_pow, eval_X, eval_C] using hz))))⟩

lemma avoid (ha : Function.Injective a) (c : ι → Cp q) :
    ∃ N : ℕ, ∀ z : cpInt q, N < orderOf (cpRed q z) → ∀ i,
      ‖c i‖ ≤ ‖∑ k, (z : Cp q) ^ a k * c k‖ := by
  by_cases hc : ∀ i, c i = 0
  · exact ⟨0, fun _ _ i => by simp [hc]⟩
  obtain ⟨j₀, h₀⟩ := not_forall.mp hc
  have : Nonempty ι := ⟨j₀⟩
  obtain ⟨j, hj⟩ := Finite.exists_max (fun i => ‖c i‖)
  have h : 0 < ‖c j‖ := (norm_pos_iff.mpr h₀).trans_le (hj j₀)
  let d : ι → cpInt q := fun i => ⟨c i / c j, by
    show ‖c i / c j‖ ≤ 1
    rw [norm_div, div_le_one h]
    exact hj i⟩
  have hj1 : d j = 1 := Subtype.ext (div_self (norm_pos_iff.mp h))
  obtain ⟨N, hN⟩ := avoid_red a ha (fun i => cpRed q (d i)) (j := j) (by simp [hj1])
  refine ⟨N, fun z hz i => (hj i).trans ?_⟩
  have hh := hN _ hz
  simp only [← map_pow, ← map_mul, ← map_sum, Ne, cpRed_zero] at hh
  simpa [d, ← mul_div_assoc, ← Finset.sum_div, norm_div, div_lt_one h] using hh

end SAV.Bridge
