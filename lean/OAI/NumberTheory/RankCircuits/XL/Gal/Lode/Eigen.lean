module

public import OAI.NumberTheory.RankCircuits.XL.Gal.Lode.Two

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Gal.Lode

open North Filter
open scoped Matrix

namespace Two

variable {K : Type*} [Field K]

def t (u : Kˣ) : K := u + (u : K)⁻¹

lemma t_one : t (1 : Kˣ) = 2 := by simp [t, one_add_one_eq_two]

lemma t_eq {u v : Kˣ} : t u = t v ↔ u = v ∨ u = v⁻¹ := by
  have h : ((u:K) - v) * ((u:K) - (↑(v⁻¹):K)) = u * (t u - t v) := by
    simp [t]
    field_simp
    ring
  simpa only [mul_eq_zero, Units.ne_zero, false_or, sub_eq_zero, Units.val_inj] using
    (congrArg (· = 0) h.symm).to_iff

lemma t_two {u : Kˣ} : t u = 2 ↔ u = 1 := by rw [← t_one, t_eq, inv_one, or_self]

lemma t_mul (u v : Kˣ) : t u * t v = t (u*v) + t (u*v⁻¹) := by
  simp [t]
  ring

lemma has_t [CharZero K] [IsAlgClosed K] (x : K) : ∃ u, x = t u := by
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (x^2 - 4) (show 0 < 2 by decide)
  have h : ((x+y)/2)*((x-y)/2) = 1 := by linear_combination -hy / 4
  refine ⟨⟨_,_,h,(mul_comm ..).trans h⟩, ?_⟩
  rw [t, ← Units.val_inv_eq_inv_val]
  change x = (x+y)/2 + (x-y)/2
  ring

lemma vec {M : Mat K} (hd : M.det = 1) {u : Kˣ} (ht : M.trace = t u) :
    ∃ v, v ≠ 0 ∧ M *ᵥ v = (u : K) • v := by
  have : ((1 : K) • M - (u : K) • 1).det = 0 := by
    rw [det_pencil, hd, ht, t]
    field_simp
    ring
  simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_zero] using
    Matrix.exists_mulVec_eq_zero_iff.mpr this

lemma trace_pow {M : Mat K} (hd : M.det = 1) {u : Kˣ} (ht : M.trace = t u) (n : ℕ) :
    (M^n).trace = t (u^n) := by
  induction n using Nat.twoStepInduction with
  | zero => rw [pow_zero, pow_zero, t_one, tr_one]
  | one => rwa [pow_one, pow_one]
  | more n h i =>
    nth_rw 1 [Nat.add_comm]
    rw [pow_add, tr_step hd, ht, ← pow_succ', i, h, mul_comm, t_mul,
      ← pow_succ, pow_succ u n, mul_inv_cancel_right, add_sub_cancel_right]

lemma tame_period {M : Mat K} (hd : M.det = 1) {u : Kˣ} (ht : M.trace = t u)
    {q : ℕ} (hq : 1 ≤ q) (h : (M^q).trace = M.trace) : u^(q^2 - 1) = 1 := by
  have hu : u^(q^2) = u := by
    rw [pow_two q, pow_mul]
    rw [trace_pow hd ht, ht] at h
    rcases t_eq.mp h with e|e
    · rw [e, e]
    · rw [e, inv_pow, e, inv_inv]
  apply mul_right_cancel (b := u^1)
  rw [pow_sub_mul_pow _ (one_le_pow₀ hq), hu, pow_one, one_mul]

open scoped Classical in
lemma t_sum {u : Kˣ} {d : ℕ} (h : u^d = 1) :
    ∑ j ∈ Finset.range d, t (u^j) = if u = 1 then (d : K) * 2 else 0 := by
  split_ifs with e
  · subst u
    simp [t_one]
  · have zs {v : Kˣ} (hv : v^d = 1) (hn : v ≠ 1) :
        ∑ j ∈ Finset.range d, (v:K)^j = 0 := by
      rw [geom_sum_eq (fun hh => hn (Units.ext hh)), ← Units.val_pow_eq_pow_val, hv,
        Units.val_one, sub_self, zero_div]
    simp only [t, Units.val_pow_eq_pow_val, ← inv_pow,
      ← Units.val_inv_eq_inv_val, Finset.sum_add_distrib]
    rw [zs h e, zs (by rw [inv_pow, h, inv_one]) (by simpa using e), add_zero]

variable [CharZero K] [IsAlgClosed K]

lemma trace_tame {M : Mat K} (hd : M.det = 1) {q : ℕ} (hq : 1 ≤ q)
    (h : (M^q).trace = M.trace) (d : ℕ) : (M^(d * (q^2 - 1))).trace = 2 := by
  obtain ⟨u,ht⟩ := has_t M.trace
  rw [trace_pow hd ht, Nat.mul_comm, pow_mul, tame_period hd ht hq h, one_pow, t_one]

lemma zero_sum {M : Mat K} (hd : M.det = 1) {d : ℕ} (hp : 0 < d)
    (h : M^d = 1) (hn : M ≠ 1) :
    ∑ j ∈ Finset.range d, (M^j).trace = 0 := by
  obtain ⟨u,ht⟩ := has_t M.trace
  have hu : u^d = 1 := t_two.mp (by rw [← trace_pow hd ht, h, tr_one])
  have hnu : u ≠ 1 := fun e => hn (finite_pos hd
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, hp, h⟩) (ht.trans (t_two.mpr e)))
  simp only [trace_pow hd ht]
  rw [t_sum hu, ite_eq_right hnu]

lemma selector {M N : Mat K} (hd : M.det = 1) (he : N.det = 1)
    {d : ℕ} (hp : 0 < d) (hm : (M^d).trace = 2) (hn : (N^d).trace = 2) :
    (∑ j ∈ Finset.range d, (M^j).trace * (N^j).trace) ≠ 0 ↔ M.trace = N.trace := by
  obtain ⟨u,hu⟩ := has_t M.trace
  obtain ⟨v,hv⟩ := has_t N.trace
  rw [trace_pow hd hu, t_two] at hm
  rw [trace_pow he hv, t_two] at hn
  simp only [trace_pow hd hu, trace_pow he hv, t_mul, ← inv_pow,
    ← mul_pow, Finset.sum_add_distrib]
  have h2 : (2 : K) ≠ 0 := by norm_num
  have h1 : (d : K) * 2 ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne') h2
  have hs : (d : K)*2 + d*2 ≠ 0 := by rw [← two_mul]; exact mul_ne_zero h2 h1
  rw [t_sum (by rw [mul_pow, hm, hn, one_mul]),
    t_sum (by rw [mul_pow, hm, inv_pow, hn, one_mul, inv_one]), hu, hv, t_eq]
  rw [← mul_eq_one_iff_eq_inv, ← (show u * v⁻¹ = 1 ↔ u = v by rw [mul_eq_one_iff_eq_inv, inv_inv])]
  split_ifs with e f f
  · exact iff_of_true hs (.inr e)
  · rw [add_zero]; exact iff_of_true h1 (.inr e)
  · rw [zero_add]; exact iff_of_true h1 (.inl f)
  · rw [zero_add]; exact iff_of_false (· rfl) (not_or.mpr ⟨f,e⟩)

end Two
