module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Request

import OAI.NumberTheory.Langlands.FinPlace.PrimeWeight
import OAI.NumberTheory.Langlands.WeightSum

/-!
# Summing the weight at places above primes
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Request

variable {K P : GField} (r : Request K P)

theorem n_le_one (v : r.V) : r.world.n v ≤ 1 :=
  v.val.toPlace.weight_le_one

theorem n_pos (v : r.V) : 0 < r.world.n v :=
  v.val.toPlace.weight_pos

theorem dot_primes (f : Nat.Primes → ℝ) :
    r.world.dot (fun v => f v.val.p) = ∑ p ∈ r.primes, f p := by
  classical
  refine (Finset.sum_attach r.places (fun v => v.toPlace.weight * f v.p)).trans ?_
  rw [places, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl (fun p _ => ?_)
    calc
      _ = ∑ v ∈ FinPlace.placesOver P p, v.toPlace.weight * f p :=
        Finset.sum_congr rfl (fun v hv => by rw [show v.p = p by simpa using hv])
      _ = _ := by rw [← Finset.sum_mul, FinPlace.sum_weight_placesOver, one_mul]
  · intro p _ q _ hne
    simp only [Function.onFun, Finset.disjoint_left, FinPlace.mem_placesOver]
    exact fun _ hp hq => hne (hp.symm.trans hq)

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Request
