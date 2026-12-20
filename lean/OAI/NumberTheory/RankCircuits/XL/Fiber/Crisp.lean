module
public import OAI.NumberTheory.RankCircuits.Mist.Absolute
public import OAI.NumberTheory.RankCircuits.XL.Silk.Basic
public import Mathlib.Algebra.Polynomial.Splits

/-!
# A Gauss criterion for split polynomials

We express it directly on values rather than using coefficient suprema.
-/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Silk


open Polynomial

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
variable {v w : AbsoluteValue F ℝ} {t : F} {p : Polynomial k}

structure Crisp (k : Type*) [Field k] [Algebra k F]
    (v : AbsoluteValue F ℝ) (t : F) : Prop where
  na : IsNonarchimedean v
  one : v t = 1
  lower : ∀ c, 1 ≤ v (t - algebraMap k F c)

lemma Crisp.add (h : Crisp k v t) (c : k) :
    v (t + algebraMap k F c) = max 1 (v (algebraMap k F c)) := by
  have : Mist.Ultra v := ⟨h.na⟩
  have e := h.lower (-c)
  rw [map_neg,sub_neg_eq_add] at e
  mist only [h.one,e]

lemma Crisp.same (h : Crisp k v t) (g : Crisp k w t)
    (base : ∀ c, v (algebraMap k F c) = w (algebraMap k F c))
    (sp : p.Splits) :
    v (aeval t p) = w (aeval t p) := by
  induction sp using Submonoid.closure_induction with
  | one => simp
  | mul _ _ _ _ ih jh => simp [ih,jh]
  | mem _ gen =>
    rcases gen with ⟨a,rfl⟩|⟨a,rfl⟩
    · simp [base]
    · simp [h.add,g.add,base]

lemma bound_sum (na : IsNonarchimedean v) {c : ℝ} (hc : 0 ≤ c)
    {α : Type*} (s : Finset α) (f : α → F) (hf : ∀ i ∈ s, v (f i) ≤ c) :
    v (∑ i ∈ s, f i) ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at hf
    exact (na ..).trans (max_le hf.1 (ih hf.2))

lemma Crisp.coeff (h : Crisp k v t) (sp : p.Splits) (n : ℕ) :
    v (algebraMap k F (p.coeff n)) ≤ v (aeval t p) := by
  have : Mist.Ultra v := ⟨h.na⟩
  induction sp using Submonoid.closure_induction generalizing n with
  | one =>
    rw [coeff_one,map_one]; split <;> simp
  | mul _ _ _ _ ih jh =>
    rw [coeff_mul,map_sum,map_mul]
    refine bound_sum h.na (v.nonneg _) _ _ (fun i _ => ?_)
    rw [map_mul]
    mist only [ih i.1,jh i.2]
  | mem _ gen =>
    rcases gen with ⟨a,rfl⟩|⟨a,rfl⟩
    · rw [aeval_C,coeff_C]; split
      · exact le_rfl
      · rw [map_zero]; mist only
    · rw [map_add,aeval_X,aeval_C,h.add,coeff_add,coeff_X,coeff_C,map_add]
      split_ifs <;> simp only [map_zero,map_one] <;> mist only

lemma in_adj {R : Span F} (hp : ∀ i, algebraMap k F (p.coeff i) ∈ R) :
    aeval t p ∈ adj R t := by
  rw [p.as_sum_support_C_mul_X_pow, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_mul,map_pow,aeval_C,aeval_X]
  exact Span.mul_mem (hp i) (range_mem_hull (fun n : ℕ => t ^ n) i)

end OAI.NumberTheory.RankCircuits.XL.Fiber
