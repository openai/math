module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Might

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Seed

open Gal

lemma Echo.pair_rec (E : Echo) (p : Nat.Primes) {α β : ℂ}
    (ha : ‖α‖ ≤ 1) (hb : ‖β‖ ≤ 1)
    (h : ∀ k : ℕ+, E (p,k) = α ^ k.val + β ^ k.val) (n : ℕ) :
    E.coeff (p.val * n) = (α+β) * E.coeff n - α*β * pushCoeff p.val E.coeff n := by
  let a : Leaf := ⟨p,1,one_pos,α,ha⟩
  let b : Leaf := ⟨p,1,one_pos,β,hb⟩
  have eq : (E - a.echo - b.echo).coeff (p.val * n) = 0 := by
    refine Echo.coeff_fade _ p ?_ (dvd_mul_right ..)
    rintro ⟨_,k⟩ rfl
    simp [Leaf.echo_apply,a,b,h]
  have an : a.n = p.val := pow_one _
  have bn : b.n = p.val := pow_one _
  rw [Leaf.coeff_sub, bn, push_mul p.prop.pos, Leaf.coeff_sub,
    Leaf.coeff_sub, an, push_mul p.prop.pos] at eq
  change _ - α * _ - β * (_ - α * _) = 0 at eq
  linear_combination eq

lemma trace_pair (A : Mat ℂ) (α β : ℂ)
    (sum : α+β = A.trace) (prod : α*β = A.det) (n : ℕ) :
    (A ^ n).trace = α ^ n + β ^ n := by
  have sq : A ^ 2 = A.trace • A - A.det • 1 := by
    ext i j
    rw [pow_two,Matrix.trace_fin_two,Matrix.det_fin_two,Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two] <;> ring
  induction n using Nat.twoStepInduction with
  | zero => simp; norm_num
  | one => simp [sum]
  | more n h h' =>
    rw [pow_add,sq,mul_sub,mul_smul_comm,mul_smul_comm,mul_one,← pow_succ,
      Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_smul,h,h',← sum,← prod]
    simp only [smul_eq_mul,pow_add,pow_one]
    ring

lemma roundPair (A : Mat ℂ) (h : ∃ n : ℕ, 0 < n ∧ A ^ n = 1) :
    ∃ α β : ℂ, Spark α ∧ Spark β ∧ α+β = A.trace ∧ α*β = A.det ∧
      ∀ n : ℕ, (A ^ n).trace = α ^ n + β ^ n := by
  obtain ⟨α,β,s,p⟩ : ∃ α β : ℂ, α+β = A.trace ∧ α*β = A.det := by
    obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (A.trace ^ 2 - 4*A.det) two_pos
    exact ⟨(A.trace+d)/2,(A.trace-d)/2,by ring, by linear_combination -hd / 4⟩
  have tr := trace_pair A α β s p
  obtain ⟨n,hn,e⟩ := h
  have sum : α ^ n + β ^ n = 2 := by rw [← tr,e]; simp
  have prod : α ^ n * β ^ n = 1 := by rw [← mul_pow,p,← Matrix.det_pow,e,Matrix.det_one]
  have ha : α ^ n = 1 := by
    refine sub_eq_zero.mp (sq_eq_zero_iff.mp ?_)
    linear_combination α^n * sum - prod
  exact ⟨α,β,⟨n,hn,ha⟩,⟨n,hn,by rw [ha,one_mul] at prod; exact prod⟩,s,p,tr⟩

end OAI.NumberTheory.RankCircuits.XL.Seed
