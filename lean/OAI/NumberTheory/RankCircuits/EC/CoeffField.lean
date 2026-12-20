module
public import OAI.NumberTheory.RankCircuits.EC.SmallSeed
public import OAI.NumberTheory.RankCircuits.EC.Coefficient
public import OAI.NumberTheory.RankCircuits.EC.Ratio

/-!
# Coefficient field
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

lemma Model.mon_ratio (E : Model) {g : ℂ ≃+* ℂ} {d : ℕ} (i : Weight d) (x : E.Match g) :
    g (E.T.mon d i (E.first x)) =
      E.ratio x ^ d * E.T.mon d i (E.second x) := by
  obtain ⟨h,k⟩ := mem_weights.mp i.property
  simp only [Theta.mon,map_mul,map_pow,sigma_ratio,X_ratio,Y_ratio,mul_pow]
  rw [mul_mul_mul_comm ((E.ratio x) ^ _) _ ((_ ^ _) ^ _),
    mul_mul_mul_comm (_*_) _ ((_ ^ _) ^ _), ←pow_mul, ←pow_mul,
    ←pow_add, ←pow_add, add_assoc, weight_eq k,Nat.sub_add_cancel h]

namespace Job.Detector
variable {E : Env} (J : Job E)

lemma X_mem {z} (hz : pr z ∈ J.full) : E.T.X z ∈ J.S := by
  by_cases h : pr z = 0
  · rw [E.T.X_period h]
    exact J.S.one_mem
  rw [E.T.X_of_ne h]
  exact J.S.mul_mem (J.S.pow_mem (J.sigma_mem hz) _) (J.x_mem hz)

lemma Y_mem {z} (hz : pr z ∈ J.full) : E.T.Y z ∈ J.S := by
  by_cases h : pr z = 0
  · rw [E.T.Y_period h]
    rcases sq_eq_one_iff.mp (eps_sq h) with a|a <;> simp [a]
  rw [E.T.Y_of_ne h]
  exact J.S.mul_mem (J.S.pow_mem (J.sigma_mem hz) _) (J.y_mem hz)

lemma mon_mem {z} (hz : pr z ∈ J.full) (d i : ℕ) : E.T.mon d i z ∈ J.S :=
  J.S.mul_mem (J.S.mul_mem (J.S.pow_mem (J.sigma_mem hz) _)
    (J.S.pow_mem (X_mem J hz) _)) (J.S.pow_mem (Y_mem J hz) _)

lemma coeff_mem {d : ℕ} {c : Weight d → ℂ}
    (h : ∀ z, pr z ∈ J.full → (∑ i, c i * E.T.mon d i z) ∈ J.S) (i) :
    c i ∈ J.S := by
  apply J.mem_of_fixed
  intro g hg
  let c' := fun i => g (c i)
  suffices c' = c from congrFun this i
  obtain ⟨s,ss,card⟩ := E.infinite_of_seeds.exists_subset_card_eq (d+1)
  apply (E.T.monMap_bijective d).injective
  refine Subtype.ext (Theta.Sec.ext_finset (E.T.monMap d c').property
    (E.T.monMap d c).property s (by omega) ?_)
  intro P hp
  obtain ⟨z,rfl⟩ := pr_surjective P
  refine ⟨_,rfl,?_⟩
  have hz : pr z ∈ J.full := E.seed_le_level _ (ss hp)
  rw [Theta.monMap_apply,Theta.monMap_apply,←hg _ (h z hz),map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_mul,hg _ (mon_mem J hz d j)]

end Job.Detector
end OAI.NumberTheory.RankCircuits.EC
