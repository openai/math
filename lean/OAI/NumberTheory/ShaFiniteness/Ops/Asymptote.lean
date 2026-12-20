module

public import OAI.NumberTheory.ShaFiniteness.Ops.Support

/-!
# Asymptotic of diagonal prices

Scaling a single input flag toward infinity washes out the fixed
height penalties on nice cuts. This gives control against a dense set
of simple test flags. Combined with the norm bound, we get metric
convergence after scaling back.
-/

public section

namespace OAI.NumberTheory.ShaFiniteness.FS
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits Filter Topology

variable {D : Script} [TapeTheory] [FlagTheory.{1}] [BasicPriceTheory]
    (S : FS D) {p : Nat.Primes} (hp : Unram D.K p)
include hp

private lemma test {y} (hy : SimpleOn S.fin y) :
    ∃ C : ℝ, ∀ x : S.State,
      pair y x ≤ pair y (S.price (p := p) (fun _ => x)) + C := by
  obtain ⟨g,hg⟩ := hy.simple.levels
  let X (i : Fin g.n) : S.states := cut y (g i.succ)
  refine ⟨∑ i, g.jump i * S.tape.ht (X i), fun x => ?_⟩
  rw [hg.pair_eq, hg.pair_eq, S.len_price hp, ← Finset.sum_mul, VPlace.sum_weight, one_mul,
    add_assoc, ← Finset.sum_add_distrib]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_add, pair_comm _ x, pair_comm _ (S.price _)]
  apply mul_le_mul_of_nonneg_left _ (g.jump_pos i).le
  have b := S.support_price hp (fun _ => x) (X := X i) (hy.mem _)
  rw [← Finset.sum_mul, VPlace.sum_weight, one_mul] at b
  exact b

lemma asymptote_price (x : S.State) :
    Tendsto (fun t : ℝ => dil t⁻¹ (S.price (p := p) (fun _ => dil t x))) atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨y,hy,hyx⟩ := (S.basis_fin.dense_simpleOn S.dense_fin).exists_dist_lt x (half_pos he)
  rw [dist_comm] at hyx
  obtain ⟨C,hC⟩ := S.test hp hy
  have lim : Tendsto (fun t : ℝ => dist y x ^ 2 + 2 * (t⁻¹ * C)) atTop
      (𝓝 (dist y x ^ 2)) := by
    simpa using ((tendsto_inv_atTop_zero.mul_const C).const_mul 2).const_add (dist y x ^ 2)
  filter_upwards [eventually_gt_atTop 0, lim.eventually
    (gt_mem_nhds ((sq_lt_sq₀ dist_nonneg (half_pos he).le).mpr hyx))] with t ht hk
  let z := dil t⁻¹ (S.price (p := p) (fun _ => dil t x))
  have it := (inv_pos.mpr ht).le
  have test : pair y x ≤ pair y z + t⁻¹ * C := by
    have k := mul_le_mul_of_nonneg_left (hC (dil t x)) it
    rw [pair_dil_right ht.le, inv_mul_cancel_left₀ ht.ne', mul_add, ← pair_dil_right it] at k
    exact k
  have norm : size z ≤ size x := by
    unfold z
    rw [size_dil it]
    refine (mul_le_mul_of_nonneg_left (S.size_price_const_le hp _) it).trans_eq ?_
    rw [size_dil ht.le, inv_mul_cancel_left₀ ht.ne']
  have d : dist y z < ε / 2 := by
    apply (sq_lt_sq₀ dist_nonneg (half_pos he).le).mp
    refine lt_of_le_of_lt ?_ hk
    rw [dist_sq_eq, dist_sq_eq]
    linarith [pow_le_pow_left₀ (size_nonneg _) norm 2]
  rw [dist_comm] at d
  exact (dist_triangle z y x).trans_lt (by linarith)

end OAI.NumberTheory.ShaFiniteness.FS
