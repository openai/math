module

public import OAI.NumberTheory.Langlands.PrimeBasic
public import OAI.NumberTheory.Langlands.IsSparse.SparseDefs

import Mathlib.Analysis.PSeries

/-! # Summability over prime powers -/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open Set Real

variable {S T : Set Nat.Primes}

lemma IsSparse.mono (h : IsSparse S) (hTS : T ⊆ S) : IsSparse T := by
  intro n
  have t := (h n).comp_injective (inclusion_injective hTS)
  simpa only [Function.comp_def, Set.inclusion] using t

lemma isSparse_of_finite (h : S.Finite) : IsSparse S := by
  let := h.fintype
  intro n
  exact (hasSum_fintype _).summable

private lemma summable_prod_bound {ι κ α : Type*} {f : ι → ℝ} {g : κ → ℝ} {h : α → ℝ}
    (e : α → ι × κ) (he : Function.Injective e)
    (fh : Summable f) (gh : Summable g) (f0 : 0 ≤ f) (g0 : 0 ≤ g) (h0 : 0 ≤ h)
    (le : ∀ i, h i ≤ f (e i).1 * g (e i).2) :
    Summable h ∧ tsum h ≤ tsum f * tsum g := by
  have fg := fh.mul_of_nonneg gh f0 g0
  have hh : Summable h := (fg.comp_injective he).of_nonneg_of_le h0 le
  refine ⟨hh, ?_⟩
  rw [fh.tsum_mul_tsum gh fg]
  exact hh.tsum_le_tsum_of_inj e he (fun x _ ↦ mul_nonneg (f0 _) (g0 _)) le fg

private def moment (σ : ℝ) (n : ℕ) (m : Nat.Primes × ℕ+) : ℝ :=
  primeWeight m * (1 + primeTime m)^n * exp (-σ * primeTime m)

private def first (σ : ℝ) (n K : ℕ) (p : Nat.Primes) : ℝ :=
  logPrime p * (1 + logPrime p)^n * exp (-((σ + 1/2) * K) * logPrime p)

private def geom (σ : ℝ) (n K j : ℕ) : ℝ :=
  (j : ℝ)^n * exp (- (σ + 1/2) * (j - (K : ℝ)) * log 2)

variable {σ : ℝ}

private lemma summable_geom (hσ : 0 < σ + 1/2) (n K : ℕ) : Summable (geom σ n K) := by
  have hs : ‖exp (-(σ+1/2) * log 2)‖ < 1 := by
    rw [norm_of_nonneg (exp_pos _).le, exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hσ) (log_pos (by norm_num))
  refine ((summable_pow_mul_geometric_of_norm_lt_one n hs).mul_right
    (exp ((σ+1/2)*K*log 2))).congr ?_
  intro j
  rw [geom, ← exp_nat_mul, mul_assoc, ← exp_add]
  congr 2
  ring

private lemma moment_le (hσ : 0 < σ + 1/2) {m : Nat.Primes × ℕ+} (n : ℕ) {K : ℕ}
    (hK : K ≤ (m.2 : ℕ)) :
    moment σ n m ≤ first σ n K m.1 * geom σ n K m.2 := by
  let ℓ := logPrime m.1
  let j : ℝ := (m.2 : ℕ)
  have hl : 0 < ℓ := logPrime_pos _
  have hj : 1 ≤ j := by dsimp [j]; exact_mod_cast m.2.pos
  have hk : 0 ≤ j - (K : ℝ) := sub_nonneg.mpr (by dsimp [j]; exact_mod_cast hK)
  have h := mul_le_mul_of_nonneg_left (show log 2 ≤ ℓ from log_two_le_logPrime _)
    (mul_nonneg hσ.le hk)
  change ℓ * exp (-(j*ℓ) / 2) * (1+j*ℓ)^n * exp (-σ * (j*ℓ)) ≤
    ℓ * (1+ℓ)^n * exp (-((σ+1/2)*K)*ℓ) * (j^n * exp (-(σ+1/2) * (j-K) * log 2))
  calc
    _ = ℓ * (1+j*ℓ)^n * (exp (-(j*ℓ) / 2) * exp (-σ * (j*ℓ))) := by ring
    _ ≤ ℓ * (j*(1+ℓ))^n * (exp (-((σ+1/2)*K)*ℓ) * exp (-(σ+1/2) * (j-K) * log 2)) := by
      rw [← exp_add, ← exp_add]
      have hj0 : 0 ≤ j := by linarith
      gcongr ℓ * ?_^n * exp ?_
      · linarith
      · linarith
    _ = _ := by rw [mul_pow]; ring

private lemma moment_sum {α β : Type*} (p : β → Nat.Primes) (m : α → Nat.Primes × ℕ+)
    (place : α → β) (hp : ∀ a, p (place a) = (m a).1) (hi : m.Injective)
    {n K : ℕ} (hk : ∀ a, K ≤ ((m a).2 : ℕ))
    (hσ : 0 < σ + 1/2) (h : Summable (fun i ↦ first σ n K (p i))) :
    Summable (fun a ↦ moment σ n (m a)) ∧
    (∑' a, moment σ n (m a)) ≤ (∑' i, first σ n K (p i)) * tsum (geom σ n K) := by
  let e (a : α) : β × ℕ := (place a, (m a).2)
  have he : e.Injective := by
    intro a b hab
    have hx : place a = place b := congrArg Prod.fst hab
    have hy : ((m a).2 : ℕ) = (m b).2 := congrArg Prod.snd hab
    exact hi (Prod.ext (by rw [← hp, ← hp, hx]) (PNat.coe_injective hy))
  refine summable_prod_bound e he h (summable_geom hσ n K) ?_ ?_ ?_ ?_
  · intro i
    change 0 ≤ first _ _ _ _
    unfold first
    have := logPrime_pos (p i)
    positivity
  · intro j
    change 0 ≤ geom _ _ _ _
    unfold geom
    positivity
  · intro a
    change 0 ≤ moment _ _ _
    unfold moment
    have := primeTime_pos (m a)
    have := primeWeight_pos (m a)
    positivity
  · intro a
    change _ ≤ first σ n K (p (place a)) * _
    rw [hp]
    exact moment_le hσ n (hk a)

/-- Polynomial loss on positive ray can be absorbed in a decaying exponential. -/
lemma polynomial_exp_bound (n : ℕ) {a b : ℝ} (hab : a < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → (1+x)^n * exp (a*x) ≤ C * exp (b*x) := by
  let d := b - a
  have hd : 0 < d := sub_pos.mpr hab
  have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  refine ⟨(n.factorial : ℝ) / d^n * exp d, by positivity, fun x hx ↦ ?_⟩
  have h := pow_div_factorial_le_exp (d*(1+x)) (by positivity) n
  calc
    _ = ((d*(1+x))^n / n.factorial) * (n.factorial / d^n * exp (a*x)) := by
        rw [mul_pow]; field_simp
    _ ≤ exp (d*(1+x)) * (n.factorial / d^n * exp (a*x)) :=
        mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by
        have e : exp (d*(1+x)) * exp (a*x) = exp d * exp (b*x) := by
          rw [← exp_add, ← exp_add]
          congr 1
          unfold d
          ring
        rw [mul_left_comm, e, mul_assoc]

private lemma summable_first {K : ℕ} (h : 1 < (σ + 1/2)*K) (n : ℕ) :
    Summable (first σ n K) := by
  obtain ⟨c,hc,hc'⟩ := exists_between (neg_lt_neg h)
  obtain ⟨C,_,hC⟩ := polynomial_exp_bound (n+1) hc
  have hs := ((summable_nat_rpow.mpr hc').mul_left C).comp_injective
    (Subtype.val_injective (p := Nat.Prime))
  change Summable (fun p : Nat.Primes ↦ C * (↑(p : ℕ) : ℝ)^c) at hs
  refine hs.of_nonneg_of_le ?_ ?_
  · intro p
    have := logPrime_pos p
    unfold first
    positivity
  · intro p
    have := logPrime_pos p
    have hp : 0 < (↑(p : ℕ) : ℝ) := by exact_mod_cast p.2.pos
    dsimp [first]
    rw [rpow_def_of_pos hp, mul_comm (log _) c]
    refine le_trans ?_ (hC (logPrime p) this.le)
    rw [pow_succ']
    gcongr
    linarith

lemma summable_primeWeight_exp_moment (h : 1/2 < σ) (n : ℕ) :
    Summable (fun m ↦ primeWeight m * (1 + primeTime m)^n * exp (-σ * primeTime m)) := by
  have hK : 1 < (σ + 1/2) * ((1 : ℕ) : ℝ) := by push_cast; linarith
  exact (moment_sum (fun p ↦ p) (fun m ↦ m) Prod.fst (fun _ ↦ rfl) (fun _ _ h ↦ h)
    (fun m ↦ m.2.pos) (by linarith : 0 < σ + 1/2) (summable_first hK n)).1

lemma summable_primeWeight_exp (h : 1/2 < σ) :
    Summable (fun m ↦ primeWeight m * exp (-σ * primeTime m)) := by
  simpa only [pow_zero, mul_one] using summable_primeWeight_exp_moment h 0

lemma summable_primeWeight_high (n : ℕ) :
    Summable (fun m : {m : Nat.Primes × ℕ+ // 3 ≤ (m.2 : ℕ)} ↦
      primeWeight m * (1 + primeTime m)^n) := by
  have h := (moment_sum (fun p ↦ p) Subtype.val (fun a ↦ a.val.1)
    (fun _ ↦ rfl) Subtype.val_injective
    (fun a : {m : Nat.Primes × ℕ+ // 3 ≤ (m.2 : ℕ)} ↦ a.property)
    (show (0 : ℝ) < 0 + 1/2 by norm_num)
    (summable_first (by norm_num) n)).1
  simpa [moment] using h

private lemma sparse_first (h : IsSparse S) (n : ℕ) :
    Summable (fun p : S ↦ first 0 n 1 p) := by
  refine (h (n+1)).of_nonneg_of_le ?_ ?_
  · intro p
    have := logPrime_pos p
    simp only [first]
    positivity
  · intro p
    have := logPrime_pos p
    have e : -((0 + 1/2) * ((1 : ℕ) : ℝ)) * logPrime p = -logPrime p / 2 := by
      push_cast; ring
    simp only [first, pow_succ', e]
    rw [mul_comm (exp _)]
    gcongr
    linarith

lemma IsSparse.summable_primeWeight_moment (h : IsSparse S) (n : ℕ) :
    Summable (fun m : {m : Nat.Primes × ℕ+ // m.1 ∈ S} ↦
      primeWeight m * (1 + primeTime m)^n) := by
  have t := (moment_sum Subtype.val Subtype.val
    (fun m : {m : Nat.Primes × ℕ+ // m.1 ∈ S} ↦ ⟨_,m.2⟩)
    (fun _ ↦ rfl) Subtype.val_injective
    (fun m ↦ m.1.2.pos) (by norm_num : (0 : ℝ) < 0 + 1/2)
    (sparse_first h n)).1
  simpa [moment] using t

lemma IsSparse.summable_primeWeight (h : IsSparse S) :
    Summable (fun m : {m : Nat.Primes × ℕ+ // m.1 ∈ S} ↦ primeWeight m) := by
  simpa only [pow_zero, mul_one] using h.summable_primeWeight_moment 0

lemma primeWeight_tsum_control :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : Set Nat.Primes,
      Summable (fun p : S ↦ primeWeight (p,1)) →
      Summable (fun m : {m : Nat.Primes × ℕ+ // m.1 ∈ S} ↦ primeWeight m) ∧
        (∑' m : {m : Nat.Primes × ℕ+ // m.1 ∈ S}, primeWeight m)
          ≤ C * ∑' p : S, primeWeight (p,1) := by
  have e (p : Nat.Primes) : first 0 0 1 p = primeWeight (p,1) := by
    simp only [first, pow_zero, mul_one, primeWeight, primeTime_one,
      zero_add, Nat.cast_one]
    congr 2
    ring
  refine ⟨tsum (geom 0 0 1), tsum_nonneg (fun _ ↦ by unfold geom; positivity), ?_⟩
  intro S h
  rw [mul_comm]
  have h' : Summable (fun p : S ↦ first 0 0 1 p) := by simpa only [e]
  have t := moment_sum Subtype.val Subtype.val
    (fun m : {m : Nat.Primes × ℕ+ // m.1 ∈ S} ↦ ⟨_,m.2⟩)
    (fun _ ↦ rfl) Subtype.val_injective
    (fun m ↦ m.1.2.pos) (by norm_num : (0 : ℝ) < 0 + 1/2) h'
  simpa [moment, e] using t

lemma IsSparse.summable_primeWeight_first (h : IsSparse S) :
    Summable (fun p : S ↦ primeWeight (p,1)) := by
  let i (p : S) : {m : Nat.Primes × ℕ+ // m.1 ∈ S} := ⟨(p,1),p.2⟩
  have hi : i.Injective := fun _ _ e ↦ Subtype.ext (congrArg Prod.fst (congrArg Subtype.val e))
  simpa only [i, Function.comp_def] using h.summable_primeWeight.comp_injective hi

end OAI.NumberTheory.Langlands
