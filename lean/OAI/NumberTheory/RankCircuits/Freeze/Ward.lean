module

public import OAI.NumberTheory.RankCircuits.Freeze.Purge

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC
open Real


namespace Job

variable {E : Env} (J : Job E)

structure Ward (n : ℕ) (t : ℝ) (x : J.K) : Prop where
  cost : (J.floatCost n t).Cost x
  ne : x ≠ 0
  unit : ∀ {p}, J.Test p → ∀ σ : FinEmb J.K p, ‖σ x‖ = 1

theorem ward_of_clear {n : ℕ} {x : J.K}
    (h : E.Clear n (J.incl x)) (ne : x ≠ 0)
    (u : ∀ {p}, J.Test p → ∀ σ : FinEmb J.K p, ‖σ x‖ = 1) :
    J.Ward n 0 x :=
  ⟨by rw [floatCost,map_zero,zero_add]; exact J.reserve_cost h, ne, u⟩

theorem ward_of_twoWay {n : ℕ} {x : J.K}
    (h : E.TwoWay n (J.incl x)) : J.Ward n 0 x :=
  J.ward_of_clear h.clear ((map_ne_zero J.incl).mp h.ne)
    (fun hp σ => by rw [← J.fin_incl]; exact h.unit hp.1 _)

theorem ward_one : J.Ward 0 0 1 := J.ward_of_twoWay (by simp; exact Base.TwoWay.one _)

variable {J} {n m : ℕ} {t s : ℝ} {x y : J.K}

theorem Stamp.ward (h : J.Stamp t x) : J.Ward (J.k^4) t x := ⟨h.cost,h.ne,h.unit⟩

theorem Ward.mono (h : J.Ward n t x) (a : n ≤ m) (b : t ≤ s) :
    J.Ward m s x := ⟨h.cost.mono (J.floatCost_mono a b), h.ne, h.unit⟩

theorem Ward.mul (h : J.Ward n t x) (g : J.Ward m s y) :
    J.Ward (n+m) (t+s) (x*y) :=
  ⟨by rw [floatCost_add]; exact h.cost.mul g.cost, mul_ne_zero h.ne g.ne,
   fun hp σ => by rw [map_mul,norm_mul,h.unit hp,g.unit hp,mul_one]⟩

theorem Ward.pow (h : J.Ward n t x) (k : ℕ) : J.Ward (k*n) (k*t) (x^k) := by
  induction k with
  | zero => simpa using J.ward_one
  | succ k ih => simpa [add_mul,pow_succ] using ih.mul h

theorem ward_prod {ι : Type*} {f : ι → J.K} {n : ι → ℕ} {t : ι → ℝ}
    (s : Finset ι) (h : ∀ i ∈ s, J.Ward (n i) (t i) (f i)) :
    J.Ward (∑ i ∈ s, n i) (∑ i ∈ s, t i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using J.ward_one
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha,Finset.prod_insert ha]
    exact (h _ (Finset.mem_insert_self ..)).mul (ih fun i hi => h _ (Finset.mem_insert_of_mem hi))

theorem Ward.arch (h : J.Ward n t x) (σ : Arch J.K) :
    ‖σ x‖ ≤ exp (t+n) := by
  rw [← J.floatCost_arch n t σ]; exact h.cost (.arch σ)

theorem Ward.whole (h : J.Ward n t x) : IsIntegral ℤ ((E.purge n : J.K) * x) :=
  J.floatCost_purge h.cost

end Job
end OAI.NumberTheory.RankCircuits.EC
