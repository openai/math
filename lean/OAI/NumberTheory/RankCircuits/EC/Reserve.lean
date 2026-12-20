module

public import OAI.NumberTheory.RankCircuits.EC.Clear
public import OAI.NumberTheory.RankCircuits.EC.Job
public import OAI.NumberTheory.RankCircuits.Place.Divisor

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Job

open Divisor Real

variable {E : Env} (J : Job E)

def reserve : Divisor J.K :=
  Divisor.arch 1 + ∑ p ∈ E.bad, bill ((p.val : J.K)⁻¹ ^ 2)

lemma reserve_nonneg : 0 ≤ J.reserve := by
  unfold reserve
  exact add_nonneg
    (by simpa using arch_mono (K:=J.K) (zero_le_one' ℝ))
    (Finset.sum_nonneg fun _ _ => bill_nonneg _)

lemma reserve_deg : J.reserve.deg ≤ 1 + 2 * (E.C : ℝ)^2 := by
  simp only [reserve, deg_add, deg_arch, deg_sum, ← ht_eq, ht_pow, ht_inv, ht_natCast,
    Nat.cast_ofNat]
  gcongr 1 + ?_
  calc
    _ ≤ ∑ _ ∈ E.bad, 2 * (E.C : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      gcongr
      exact (log_le_self (by positivity)).trans (by exact_mod_cast E.bad_le p hp)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, sq, mul_left_comm (2:ℝ)]
      gcongr
      have := E.C_dom
      exact_mod_cast show E.bad.card ≤ E.C from by omega

lemma reserve_arch (σ : Arch J.K) : J.reserve (.arch σ) = 1 := by
  simp only [reserve, Divisor.add_apply, arch_arch, Divisor.sum_apply]
  rw [Finset.sum_eq_zero, add_zero]
  intro p _
  rw [bill_pow]
  simp [bill_inv, bill_natCast, prin_apply]

lemma reserve_fin (p : Nat.Primes) (e : FinEmb J.K p) :
    J.reserve (.fin ⟨p,e⟩) = if p ∈ E.bad then 2 * log p.val else 0 := by
  simp only [reserve, Divisor.add_apply, arch_fin, Divisor.sum_apply, zero_add]
  classical
  conv_rhs =>
    rw [← Finset.sum_ite_eq' E.bad p (fun q => 2 * log q.val)]
  apply Finset.sum_congr rfl
  intro q _
  split
  · rename_i eq; subst q
    rw [bill_pow]
    simp [bill_inv, bill_natCast, prin_apply, cp_norm_p]
  · rename_i ne
    have h : ¬p.val ∣ q.val := by
      rw [Nat.prime_dvd_prime_iff_eq p.prop q.prop]
      exact fun he => ne (Subtype.ext he.symm)
    rw [bill_pow]
    simp [bill_inv, bill_natCast, prin_apply, cp_norm_nat_unit.mpr h]

def world : Place J.K → World
  | .arch σ => .inf (J.arch σ)
  | .fin ⟨_,e⟩ => .fin (J.fin e)

lemma world_v (v : Place J.K) (x : J.K) :
    (J.world v).v (J.incl x) = v.abs x := by
  rcases v with σ | ⟨p,e⟩
  · exact congrArg _ (J.arch_incl σ x)
  · exact congrArg _ (J.fin_incl e x)

lemma reserve_cover (v : Place J.K) : E.relief (J.world v) ≤ J.reserve v := by
  rcases v with σ|⟨p,e⟩
  · rw [reserve_arch]; exact le_rfl
  · rw [world, Base.relief_fin, reserve_fin]
    split
    · have : Real.log 2 ≤ Real.log p.val :=
        Real.log_le_log (by norm_num) (by exact_mod_cast p.prop.two_le)
      linarith [Real.log_two_gt_d9]
    · exact le_rfl

lemma reserve_allow (v : Place J.K) (n : ℕ) :
    E.allow (J.world v) n ≤ Real.exp ((n • J.reserve) v) := by
  rw [Base.allow, Divisor.nsmul_apply, nsmul_eq_mul, mul_comm _ (n:ℝ)]
  gcongr; apply J.reserve_cover

lemma reserve_cost {n : ℕ} {x : J.K} (h : E.Clear n (J.incl x)) :
    (n • J.reserve).Cost x := by
  intro v
  rw [← world_v]
  exact (h _).trans (J.reserve_allow _ _)

end OAI.NumberTheory.RankCircuits.EC.Job
