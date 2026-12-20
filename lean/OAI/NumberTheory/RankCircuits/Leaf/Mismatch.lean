module

public import OAI.NumberTheory.RankCircuits.Leaf.Empirical

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Leaf
open Finset Real
open scoped BigOperators

variable {P A I : Type*} [Fintype P] [Nonempty P] [Fintype A]

lemma option_H [Nonempty A] (x : P → Option A) :
    H x ≤ log 2 + (𝔼 p, if (x p).isSome then (1:ℝ) else 0) * log (Fintype.card A) := by
  have ha : 0 < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let m (a : Option A) : ℝ := if a.isSome then 2⁻¹ * (Fintype.card A : ℝ)⁻¹ else 2⁻¹
  have pos a : 0 < m a := by unfold m; split <;> positivity
  let q := Prob.ofMass m (fun a => (pos a).le) (by
    simp [finsum_eq_sum_of_fintype,Fintype.sum_option,m]
    field_simp; ring)
  have eq (a) : q.mass a = m a := Prob.mass_ofMass ..
  refine ((law x).entropy_le_cross q (by intro a _; rw [eq]; exact pos _)).trans_eq ?_
  rw [law,Prob.avg_map,avg_unif,expect_mul, ← Fintype.expect_const (ι := P) (log 2),
    ← expect_add_distrib]
  refine expect_congr rfl fun p _ => ?_
  rw [eq]
  unfold m
  split
  · rw [log_mul (by positivity) (by positivity),log_inv,log_inv]; ring
  · rw [log_inv]; ring

variable [DecidableEq A]

theorem mismatch [Fintype I] [Nonempty A] (x y : P → I → A) :
    H (fun p => (x p,y p)) - H x ≤
      Fintype.card I * log 2 +
      (∑ i, 𝔼 p, if x p i ≠ y p i then (1:ℝ) else 0) * log (Fintype.card A) := by
  let flag i p := if x p i ≠ y p i then some (y p i) else none
  let f p i := flag i p
  have info : Factors (fun p => (x p,y p)) (fun p => (x p, f p)) := by
    intro p q e
    obtain ⟨hx,hf⟩ := Prod.mk.inj e
    refine Prod.ext hx (funext fun i => ?_)
    have get r : y r i = (f r i).getD (x r i) := by unfold f flag; split <;> simp_all
    change y p i = y q i
    rw [get,hx,hf,get]
  rw [sub_le_iff_le_add',sum_mul, ← nsmul_eq_mul, ← card_univ, ← sum_const, ← sum_add_distrib]
  refine info.H_le.trans ((H_pair_le ..).trans (add_le_add le_rfl
    ((H_pi_le flag).trans (sum_le_sum fun i _ => (option_H _).trans_eq ?_))))
  have e p : (flag i p).isSome ↔ x p i ≠ y p i := by
    unfold flag; split <;> simp_all
  simp_rw [e]

/-- Maximal coupling via a minimizing permutation; mismatch at most L¹. -/
theorem couple_perm (x y : P → A) :
    ∃ e : Equiv.Perm P,
      (𝔼 p, if x p ≠ y (e p) then (1:ℝ) else 0) ≤
      ∑ a, |(law x).mass a - (law y).mass a| := by
  classical
  let := Fintype.ofFinite (Equiv.Perm P)
  let c (e : Equiv.Perm P) p := if x p ≠ y (e p) then (1:ℝ) else 0
  obtain ⟨e,-,he⟩ := exists_min_image univ (fun e => ∑ p, c e p) univ_nonempty
  have no (p q) (hp : x p ≠ y (e p)) (hq : x q ≠ y (e q)) : x p ≠ y (e q) := by
    intro eq
    refine (he ((Equiv.swap p q).trans e) (mem_univ _)).not_gt (sum_lt_sum ?_ ⟨p,mem_univ _,?_⟩)
    · intro r _
      unfold c
      by_cases h : x r ≠ y (e r)
      · rw [ite_eq_left h]; split <;> norm_num
      · rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne
          (show r ≠ p by rintro rfl; exact h hp) (show r ≠ q by rintro rfl; exact h hq)]
    · unfold c; rw [ite_eq_left hp,Equiv.trans_apply,Equiv.swap_apply_left,ite_eq_right (not_not.mpr eq)]
      norm_num
  let bad a := ∃ p, x p = a ∧ x p ≠ y (e p)
  let f a := if bad a then (1:ℝ) else 0
  have eq p : c e p = f (x p) - f (y (e p)) := by
    unfold c
    split
    · rename_i h
      have nb : ¬bad (y (e p)) := by rintro ⟨q,hq,ne⟩; exact no q p ne h hq
      unfold f; rw [ite_eq_left ⟨p,rfl,h⟩,ite_eq_right nb,sub_zero]
    · rename_i h
      rw [not_not.mp h,sub_self]
  refine ⟨e,?_⟩
  change (𝔼 p, c e p) ≤ _
  simp_rw [eq]
  rw [expect_sub_distrib,(Uniform.equiv e).expect (fun p => f (y p)), ← avg_unif, ← avg_unif]
  change (law x).avg f - (law y).avg f ≤ _
  rw [Prob.avg_eq_sum, Prob.avg_eq_sum, ← sum_sub_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [← sub_mul]
  unfold f
  split
  · rw [mul_one]; exact le_abs_self _
  · rw [mul_zero]; exact abs_nonneg _

end OAI.NumberTheory.RankCircuits.Leaf
