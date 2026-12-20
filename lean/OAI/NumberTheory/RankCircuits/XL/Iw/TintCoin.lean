module

public import OAI.NumberTheory.RankCircuits.XL.Iw.Pale

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)
open Auto

variable {p : Primes}
local notation "O" => ℤ_[p]
local notation "G" => (ball p 2)
variable {n m d e : ℕ}

lemma fact_cost (p : Primes) (n : ℕ) : (n.factorial : ℤ_[p]) ∣ (p.val : ℤ_[p]) ^ n := by
  rw [← Nat.ordProj_mul_ordCompl_eq_self n.factorial p.val, Nat.cast_mul, Nat.cast_pow]
  have u := (padic_isUnit_natCast p _).mpr (Nat.not_dvd_ordCompl p.property (Nat.factorial_ne_zero n))
  have e := pow_dvd_pow (p.val : ℤ_[p])
    (show n.factorial.factorization p.val ≤ n by
      rw [Nat.factorization_def _ p.property]; exact padicValNat_factorial_le _ _)
  exact (mul_dvd_mul e (u.dvd (a := (1 : ℤ_[p])))).trans (by rw [mul_one])

lemma pale_falling (v : G → ℕ) (hv : Pale m 1 (fun u => (v u : O))) (k : ℕ) :
    Pale m k (fun u => ((v u).descFactorial k : O)) := by
  induction k with
  | zero => simpa using (pale_const (m := m) (d := 0) (1 : O))
  | succ k ih =>
    convert ((hv.sub (pale_const k)).mul ih).mono (show 1+k ≤ k+1 by omega) using 1
    funext u
    rw [Nat.descFactorial_succ, Nat.cast_mul]
    rcases lt_or_ge (v u) k with h|h
    · rw [Nat.descFactorial_of_lt h, Nat.cast_zero, mul_zero, mul_zero]
    · rw [Nat.cast_sub h]

lemma pale_choose (v : G → ℕ) (hv : Pale m 1 (fun u => (v u : O))) (k : ℕ) :
    Pale m k (fun u => ((v u).choose k : O) * p.val ^ k) := by
  obtain ⟨a,ha⟩ := fact_cost p k
  convert (pale_falling v hv k).scale a using 1
  funext u
  rw [ha, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  ring

variable {f g : ↥(ball p 2) → Divs p}

/-- Pale lift with coin level d. -/
def TintCoin (m d : ℕ) (f : G → Divs p) : Prop :=
  ∃ a, Pale m d a ∧ ∀ u, a u • Divs.coin p d = f u

lemma tint_const (x : Divs p) (hx : p.val ^ d • x = 0) : TintCoin m d (fun _ => x) := by
  obtain ⟨a,rfl⟩ := Divs.exists_coins p d x hx
  exact ⟨_, pale_const a.val, fun _ => rfl⟩

lemma TintCoin.add (hf : TintCoin m d f) (hg : TintCoin m d g) :
    TintCoin m d (fun u => f u + g u) := by
  obtain ⟨a,ha,he⟩ := hf
  obtain ⟨b,hb,he'⟩ := hg
  exact ⟨_, ha.add hb, fun u => by rw [add_smul, he, he']⟩

lemma tint_sum {ι : Type} (s : Finset ι) (f : ι → G → Divs p)
    (hf : ∀ i ∈ s, TintCoin m d (f i)) :
    TintCoin m d (fun u => ∑ i ∈ s, f i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact tint_const 0 (smul_zero _)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self ..)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

lemma TintCoin.choose (hf : TintCoin m d f) (v : G → ℕ)
    (hv : Pale m 1 (fun u => (v u : O))) (k : ℕ) :
    TintCoin m (d+k) (fun u => (v u).choose k • f u) := by
  obtain ⟨a,ha,he⟩ := hf
  refine ⟨_, ha.mul (pale_choose v hv k), ?_⟩
  intro u
  rw [mul_smul, mul_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul,
    Nat.cast_smul_eq_nsmul, Divs.coin_add, smul_comm, he]

open MvPolynomial

lemma TintCoin.lift (hf : TintCoin d d f) :
    ∃ P : MvPolynomial (Fin 4) ℚ_[p], P.totalDegree ≤ 4*d ∧
      ∀ u, Divs.reduce p (eval (colors u) P) = f u := by
  obtain ⟨a,ha,he⟩ := hf
  obtain ⟨g,⟨Q,hQ,eq⟩,hg⟩ := ha.output
  refine ⟨Q * C ((p.val : ℚ_[p]) ^ d)⁻¹,
    (totalDegree_mul _ _).trans (by rw [totalDegree_C]; omega), fun u => ?_⟩
  rw [map_mul, eval_C, eq, ← Divs.smul_reduce, ← Divs.coin, ← he,
    Divs.smul_coin_eq, residue_eq_iff]
  exact hg u

end OAI.NumberTheory.RankCircuits.XL.Iw
