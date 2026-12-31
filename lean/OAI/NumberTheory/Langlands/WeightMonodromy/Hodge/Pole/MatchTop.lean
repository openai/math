module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Rad
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.LinearAlgebra.Charpoly.Basic

/-!
# Choosing q to match moments at the top order

Match the fault, composed with any given moment. Also force the top J
coefficients of q to vanish by matching at the auxiliary eigenvalues
0,…,J−1. This will make *both* the scalar and the matrix Padé families
regular.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole

open Module Module.End Polynomial Finset

variable {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

lemma expand (N : ℕ) (p : K[X]) (hp : p.natDegree < N) :
    ∃ c : ℕ → K, ∑ i ∈ range N, c i • Ring.choose X i = p := by
  let c (i : ℕ) := (fwdDiff 1)^[i] (fun x => p.eval x) 0
  refine ⟨c, eq_of_infinite_eval_eq _ _ ?_⟩
  refine ((Set.Ici_infinite N).image (Nat.cast_injective (R := K)).injOn).mono ?_
  rintro _ ⟨n,hn,rfl⟩
  have e := shift_eq_sum_fwdDiff_iter 1 (fun x => p.eval x) n 0
  rw [zero_add, nsmul_one] at e
  change aeval (n : K) (∑ i ∈ range N, c i • Ring.choose X i) = p.eval (n : K)
  simp only [map_sum, map_smul, Ring.map_choose, aeval_X, Ring.choose_natCast, smul_eq_mul]
  rw [e, ← sum_subset (range_mono (Nat.le_succ_of_le hn))]
  · exact sum_congr rfl fun i _ => (mul_comm ..).trans (nsmul_eq_mul ..).symm
  · intro i _ hi
    rw [fwdDiff_iter_eq_zero_of_degree_lt (hp.trans_le (by simpa using hi)), Pi.zero_apply, smul_zero]

variable (A : End K V)

lemma all_top (N : ℕ) (hpos : 0 < N) (hN : finrank K V ≤ N)
    (p : K[X]) :
    ∃ q : ℕ → K, q 0 = 1 ∧ (∀ i > N, q i = 0) ∧ wave A q N = aeval A p := by
  let b := Ring.choose (X : K[X]) N
  let r := (p - b) %ₘ A.charpoly
  have hd : r.degree < N := (degree_modByMonic_lt _ A.charpoly_monic).trans_le
    (degree_le_of_natDegree_le (A.charpoly_natDegree.le.trans hN))
  have hd' : r.natDegree < N := by
    by_cases hr : r = 0
    · simpa [hr] using hpos
    rw [degree_eq_natDegree hr] at hd
    exact_mod_cast hd
  obtain ⟨c,hc⟩ := expand _ r hd'
  let q (i : ℕ) := if i = 0 then 1 else if N < i then 0 else c (N-i)
  have hq : q 0 = 1 := by simp [q]
  have htop : rad q N = r + b := by
    rw [rad, sum_range_succ, tsub_self, hq, one_smul, ← hc]
    refine congrArg (· + b) (sum_congr rfl fun i hi => ?_)
    rw [mem_range] at hi
    simp [q, Nat.sub_sub_self hi.le, Nat.sub_pos_of_lt hi |>.ne']
  refine ⟨q, hq, fun i hi => by simp [q, hi, (hpos.trans hi).ne'], ?_⟩
  rw [wave, htop]
  dsimp [r]
  rw [modByMonic_eq_sub_mul_div, map_add, map_sub, map_sub, map_mul, A.aeval_self_charpoly,
    zero_mul, sub_zero, sub_add_cancel]

public theorem match_top (N J : ℕ) (hpos : 0 < N) (hN : finrank K V + J ≤ N)
    (c : K) (n : ℕ) :
    ∃ q : ℕ → K, q 0 = 1 ∧ (∀ i > N-J, q i = 0) ∧
      wave A q N = (c • fault A) * wave A (spike n) N := by
  -- add auxiliary eigenspaces
  let E : End K (Fin J → K) := .pi fun i => (i.val : K) • LinearMap.proj i
  let B := A.prodMap E
  obtain ⟨f,hf⟩ := fault_poly B
  obtain ⟨q,hq,hq',ht⟩ := all_top B N hpos (by simpa using hN)
    ((c • f) * rad (spike n) N)
  rw [map_mul, map_smul, hf] at ht
  change _ = _ * wave B _ _ at ht
  have hz (i : ℕ) (hi : i < J) : aeval (i : K) (rad q N) = 0 := by
    let I : Fin J := ⟨i,hi⟩
    let x : V × (Fin J → K) := (0, Pi.single I 1)
    have hx : B x = (i : K) • x := by
      refine Prod.ext (by simp [B, x]) ?_
      ext j
      by_cases h : j = I
      · subst j; simp [B, E, x, I]
      · simp [B, E, x, h]
    have hn : x ≠ 0 := fun h => by simpa [x] using congrArg (fun z => z.2 I) h
    have hfx : fault B x = 0 := fault_eigen B i (by simpa using hx)
    suffices aeval (i : K) (rad q N) • x = 0 by
      exact (smul_eq_zero.mp this).resolve_right hn
    rw [← wave_eigen _ _ _ hx, ht, mul_apply, wave_eigen _ _ _ hx, LinearMap.smul_apply,
      map_smul, hfx, smul_zero, smul_zero]
  refine ⟨q,hq,fun i hi => ?_,?_⟩
  · rcases lt_or_ge N i with h|h
    · exact hq' _ h
    · exact skip_top q N J (by omega) hz i hi h
  · let π := LinearMap.fst K V (Fin J → K)
    have hp : ∀ x, A (π x) = π (B x) := fun _ => rfl
    ext x
    change wave A q N (π (x,0)) = ((c • fault A) * wave A (spike n) N) (π (x,0))
    rw [wave_natural _ _ _ _ hp, ht, mul_apply, mul_apply, wave_natural _ _ _ _ hp,
      LinearMap.smul_apply, LinearMap.smul_apply, map_smul, fault_natural _ _ _ hp]

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole
