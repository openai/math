module

public import OAI.NumberTheory.RankCircuits.Analytic.HW.Table
public import OAI.NumberTheory.RankCircuits.Analytic.HW.Local
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.HW

open Window DirSeries

def angles (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) : Table where
  a q := S.indicator (fun p => 2 * Real.cos (q.k * θ p)) q.p
  bound q := by
    unfold Set.indicator
    split
    · cash [Real.abs_cos_le_one ((q.k : ℝ) * θ q.p)]
    · norm_num

section
open Complex

private def aroot (p : Nat.Primes) (a : ℝ) (s : ℂ) : ℂ :=
  exp (a*I) * exp (-(s+1/2)*logp p)

variable (p : Nat.Primes) (a : ℝ) {s : ℂ}

private lemma root_lt (hs : 0 < s.re) : ‖aroot p a s‖ < 1 := by
  simp [aroot, norm_exp]
  cash [logp_pos p]

private lemma root_pair (n : ℕ) :
    aroot p a s ^ n + aroot p (-a) s ^ n =
      ((2*Real.cos (n*a) : ℝ) : ℂ) * exp (-(s+1/2)*(n*logp p)) := by
  rw [aroot, aroot, mul_pow, mul_pow, ← add_mul]
  simp_rw [← exp_nat_mul]
  push_cast
  rw [cos]
  ring_nf

private lemma root_z :
    exp (-(s+1/2)*logp p) = (Real.sqrt p.val : ℂ) * basePow p (1+s) := by
  have hsqrt : Real.sqrt p.val = Real.exp (logp p / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by exact_mod_cast p.property.pos)]
    congr 1
    cash unfold [logp]
  rw [hsqrt, ofReal_exp, ofReal_div, basePow_eq, ← exp_add]
  congr 1
  unfold logp
  push_cast
  ring

private lemma root_den (E : WeierstrassCurve ℚ) (hn : Nice E p a) :
    (1 - aroot p a s) * (1 - aroot p (-a) s) = den E p (1+s) := by
  have hp : aroot p a s * aroot p (-a) s = p.val * basePow p (1+s)^2 := by
    rw [aroot, aroot, mul_mul_mul_comm, ← exp_add]
    rw [ofReal_neg, neg_mul, add_neg_cancel, exp_zero, one_mul, root_z, ← sq, mul_pow,
      ← ofReal_pow, Real.sq_sqrt (by positivity), ofReal_natCast]
  have h := root_pair (s := s) p a 1
  rw [pow_one, pow_one, Nat.cast_one, one_mul, Nat.cast_one, one_mul, root_z] at h
  rw [hn]
  push_cast at h ⊢
  linear_combination hp - h


private lemma logsum {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ+ => z^k.val / k.val) (-log (1-z)) := by
  refine (Function.Injective.hasSum_iff (g := fun k : ℕ+ => k.val)
    Subtype.val_injective ?_).mpr (hasSum_taylorSeries_neg_log hz)
  rintro (_|n) hn
  · simp
  · exact False.elim (hn ⟨⟨_, n.succ_pos⟩, rfl⟩)

variable {S : Set Nat.Primes} {θ : Nat.Primes → ℝ} {E : WeierstrassCurve ℚ}

private lemma per_p (hs : 0 < s.re) (hp : p ∈ S) (hn : Nice E p (θ p)) :
    exp (∑' k, term (angles S θ).coeff (s+1/2) (p,k)) = localFactor E (1+s) p := by
  have ht := (logsum (root_lt p (θ p) hs)).add (logsum (root_lt p (-(θ p)) hs))
  have he (k : ℕ+) : term (angles S θ).coeff (s+1/2) (p,k) =
      aroot p (θ p) s ^ k.val / k.val + aroot p (-(θ p)) s ^ k.val / k.val := by
    rw [← add_div, root_pair, term, Table.coeff]
    change (↑(S.indicator (fun q => 2*Real.cos (k.val*θ q)) p : ℝ) / (k.val:ℂ)) *
      exp (-(s+1/2)*↑(k.val*logp p)) = _
    rw [Set.indicator_of_mem hp]
    push_cast
    ring

  have hroot (b) : 1 - aroot p b s ≠ 0 :=
    sub_ne_zero.mpr (fun e => (root_lt p b hs).ne (by rw [← e, norm_one]))
  simp_rw [he]
  rw [ht.tsum_eq, exp_add, exp_neg, exp_neg, exp_log (hroot _), exp_log (hroot _),
    ← mul_inv, root_den _ _ E hn]
  rfl

end

def badPart (E : WeierstrassCurve ℚ) {S : Set Nat.Primes} (hS : Sᶜ.Finite) (s : ℂ) :=
  ∏ p ∈ hS.toFinset, localFactor E s p

variable {E : WeierstrassCurve ℚ} {S : Set Nat.Primes}

lemma badPart_reg (hS : Sᶜ.Finite) {s : ℂ} (hs : 1 ≤ s.re) :
    AnalyticAt ℂ (badPart E hS) s ∧ badPart E hS s ≠ 0 := by
  refine ⟨?_, Finset.prod_ne_zero_iff.mpr (fun p _ => (localFactor_reg _ p hs).2)⟩
  unfold badPart
  exact Finset.analyticAt_fun_prod _ (fun p _ => (localFactor_reg E p hs).1)


lemma angles_prod (hS : Sᶜ.Finite) {θ : Nat.Primes → ℝ} (hn : ∀ p ∈ S, Nice E p (θ p))
    {s : ℂ} (hs : 1/2 < s.re) :
    HasProd (localFactor E (1+s))
      (badPart E hS (1+s) * Complex.exp (total (angles S θ).coeff (s+1/2))) := by
  classical
  have ha := ((angles S θ).coeff_abs (show 1 < (s+1/2).re by simp; cash)).sum
  have hg : HasProd (fun p => Complex.exp (∑' k, term (angles S θ).coeff (s+1/2) (p,k)))
      (Complex.exp (total (angles S θ).coeff (s+1/2))) := by
    rw [total, ha.tsum_prod]
    unfold HasProd
    simp_rw [← Complex.exp_sum]
    exact (Complex.continuous_exp.tendsto _).comp ha.prod.hasSum
  have hb : HasProd (fun p => if p ∈ S then 1 else localFactor E (1+s) p)
      (badPart E hS (1+s)) := by
    unfold badPart
    have he : ∀ p ∈ hS.toFinset, (if p ∈ S then 1 else localFactor E (1+s) p) = localFactor E (1+s) p :=
      fun p hp => ite_eq_right (hS.mem_toFinset.mp hp)
    rw [← Finset.prod_congr rfl he]
    exact hasProd_prod_of_ne_finset_one (fun p hp => ite_eq_left (by simpa using hp))
  refine (hb.mul hg).congr_fun (fun p => ?_)
  split
  · rename_i hp
    rw [one_mul, per_p p (by cash) hp (hn p hp)]
  · rename_i hp
    simp [term, Table.coeff, angles, DirSeries.PP.p, hp]

end OAI.NumberTheory.RankCircuits.HW
