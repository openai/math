module
public import OAI.NumberTheory.RankCircuits.Place.Divisor

/-!
# Selecting almost-disjoint divisors

Averaging trick for the collision layout. Given a random family
of nonnegative divisors, each degree at most U, trim away clashes.
Lose degree only on the pair overlaps. To bound expected loss,
vary randomness preserving one divisor while diluting support
of the other.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Dilute

open Fintype

variable {K : Type*} [Field K] [NumberField K]
    {S T : Type*} [Fintype S] [Fintype T]

/-- U clears S copies of expected degree. -/
def Light (S : Type*) [Fintype S] (U : ℝ) (x : T → Divisor K) : Prop :=
  (card S:ℝ) * (∑ t, (x t).deg) ≤ card T * U

variable (S) {U : ℝ} {x y : T → Divisor K}

lemma light_zero (up : 0 ≤ U) : Light S U (fun _ : T ↦ (0 : Divisor K)) := by
  simp [Light]
  positivity

lemma light_disjoint (up : 0 ≤ U)
    (disjoint : ∀ t v, 0 < x t v → 0 < y t v → False) :
    Light S U (fun t ↦ x t ⊓ y t) := by
  refine le_trans ?_ (light_zero (T := T) (K := K) S up)
  gcongr
  rename_i t _
  apply Divisor.deg_mono
  intro v
  rw [Divisor.zero_apply,Divisor.inf_apply]
  by_contra! h
  exact disjoint t v (lt_min_iff.mp h).1 (lt_min_iff.mp h).2

lemma light_swing [Nonempty S]
    (xd : ∀ t, (x t).deg ≤ U) (xp : ∀ t, 0 ≤ x t) (yp : ∀ t, 0 ≤ y t)
    (spin : S → Equiv.Perm T)
    (fixed : ∀ s t, x (spin s t) = x t)
    (rare : ∀ t v s r, 0 < y (spin s t) v → 0 < y (spin r t) v → s = r) :
    Light S U (fun t ↦ x t ⊓ y t) := by
  have part (t) : (∑ s, x (spin s t) ⊓ y (spin s t)) ≤ x t := by
    intro v
    obtain ⟨s,max⟩ := Finite.exists_max (fun s ↦ y (spin s t) v)
    rw [Divisor.sum_apply,Finset.sum_eq_single_of_mem s (Finset.mem_univ _)]
    · rw [fixed]
      exact inf_le_left (α := Divisor K) v
    · intro r _ ne
      rw [Divisor.inf_apply]
      have n : y (spin r t) v = 0 :=
        le_antisymm (not_lt.mp (fun h ↦ ne (rare t v r s h (h.trans_le (max r))))) (yp _ v)
      rw [n]
      exact min_eq_right (xp _ v)
  unfold Light
  calc
    _ = ∑ s, ∑ t, (x (spin s t) ⊓ y (spin s t)).deg := by
      simp only [show ∀ s, (∑ t, (x (spin s t) ⊓ y (spin s t)).deg) = _ from
          fun s ↦ Equiv.sum_comp (spin s) (fun t ↦ (x t ⊓ y t).deg),
        Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

    _ = ∑ t, (∑ s, x (spin s t) ⊓ y (spin s t)).deg := by
      rw [Finset.sum_comm]
      simp_rw [Divisor.deg_sum]
    _ ≤ ∑ _t : T, U := Finset.sum_le_sum fun t _ ↦
      (Divisor.deg_mono (part t)).trans (xd t)
    _ = _ := by simp

variable {I : Type*} [Fintype I]

lemma light_sum (x : I → T → Divisor K) (h : ∀ i, Light S U (x i)) :
    Light S (card I * U) (fun t ↦ ∑ i, x i t) := by
  unfold Light
  simp_rw [Divisor.deg_sum]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine (Finset.sum_le_sum (fun i _ ↦ h i)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_left_comm]

lemma pick [Nonempty S] [Nonempty T] (h : Light S U x) :
    ∃ t, (x t).deg ≤ U / card S := by
  obtain ⟨t,_,e⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty
    (show (∑ t, card S * (x t).deg) ≤ ∑ _t : T, U by
      rw [← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; exact h)
  exact ⟨t, (le_div_iff₀' (by positivity)).mpr e⟩

theorem trim [Nonempty S] [Nonempty T] (up : 0 ≤ U)
    (d : I → T → Divisor K) (conflict : I → I → Prop)
    (pos : ∀ i t, 0 ≤ d i t)
    (h : ∀ i j, conflict i j → Light S U (fun t ↦ d i t ⊓ d j t)) :
    ∃ (t : T) (e : I → Divisor K),
      (∀ i, 0 ≤ e i) ∧
      (∀ i, e i ≤ d i t) ∧
      (∀ i, (d i t).deg ≤ (e i).deg + (card I:ℝ)^2 * U / card S) ∧
      ∀ i j, conflict i j → ∀ v, 0 < e i v → 0 < e j v → False := by
  classical
  let z (p : I × I) :=
    if conflict p.1 p.2 then (fun t ↦ d p.1 t ⊓ d p.2 t) else (fun _ ↦ 0)
  have good p : Light S U (z p) := by
    unfold z
    split
    · exact h _ _ ‹_›
    · exact light_zero S up

  obtain ⟨t,ht⟩ := pick S (light_sum S z good)
  rw [card_prod,Nat.cast_mul,←sq] at ht
  have zp p : 0 ≤ z p t := by
    unfold z
    split
    · exact le_inf (pos _ _) (pos _ _)
    · exact le_rfl
  let loss := ∑ p, z p t
  have lp : 0 ≤ loss := Finset.sum_nonneg fun p _ ↦ zp p
  let e i := (d i t - loss) ⊔ 0
  refine ⟨t,e,fun _ ↦ le_sup_right,
    fun i ↦ sup_le (sub_le_self _ lp) (pos _ _),?_,?_⟩
  · intro i
    have c : (d i t).deg ≤ (e i + loss).deg :=
      Divisor.deg_mono (sub_le_iff_le_add.mp le_sup_left)
    rw [Divisor.deg_add] at c
    exact c.trans (add_le_add le_rfl ht)
  intro i j g v hi hj
  have l : z (i,j) t ≤ loss := Finset.single_le_sum (fun p _ ↦ zp p) (Finset.mem_univ _)
  have low : min (d i t v) (d j t v) ≤ loss v := by simpa [z,g] using l v
  simp [e] at hi hj
  exact low.not_gt (lt_min hi hj)

end OAI.NumberTheory.RankCircuits.EC.Dilute
