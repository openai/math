module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Congruence
public import OAI.NumberTheory.RankCircuits.XL.Auto.Elementary
public import OAI.NumberTheory.RankCircuits.XL.Auto.Integral
public import OAI.NumberTheory.RankCircuits.XL.Auto.Rational

/-!
# Density of integral special linear matrices in the profinite ones
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


namespace KA

def upper (a : ZHat) : KA := fun q => GL2.upper (a q)

@[simp] lemma upper_apply (a : ZHat) (q : Primes) :
    upper a q = GL2.upper (a q) := rfl

@[simp] lemma det_upper (a : ZHat) : det (upper a) = 1 := funext fun _ => GL2.det_upper _

lemma upper_add (a b : ZHat) : upper (a+b) = upper a * upper b :=
  funext fun _ => GL2.upper_add ..

lemma upper_neg (a : ZHat) : upper (-a) = (upper a)⁻¹ :=
  funext fun _ => GL2.upper_neg _

lemma continuous_upper : Continuous upper :=
  continuous_pi fun q => GL2.continuous_upper.comp (continuous_apply q)

@[simp] lemma sgK_upper (n : ℤ) : sgK (SG.upper n) = upper n := by
  funext q
  simp

def lower (a : ZHat) : KA := fun q => GL2.lower (a q)

@[simp] lemma lower_apply (a : ZHat) (q : Primes) :
    lower a q = GL2.lower (a q) := rfl

@[simp] lemma det_lower (a : ZHat) : det (lower a) = 1 := funext fun _ => GL2.det_lower _

lemma lower_add (a b : ZHat) : lower (a+b) = lower a * lower b :=
  funext fun _ => GL2.lower_add ..

lemma lower_neg (a : ZHat) : lower (-a) = (lower a)⁻¹ :=
  funext fun _ => GL2.lower_neg _

lemma continuous_lower : Continuous lower :=
  continuous_pi fun q => GL2.continuous_lower.comp (continuous_apply q)

@[simp] lemma sgK_lower (n : ℤ) : sgK (SG.lower n) = lower n := by
  funext q
  simp

lemma factor_SL (k : KA) (h : det k = 1) :
    ∃ w x y z, k = lower w * (upper x * lower y * upper z) := by
  choose w x y z e using fun q => GL2.factor_SL (k q) (congrFun h q)
  exact ⟨w,x,y,z,funext e⟩

lemma SL_mem (k : KA) (h : det k = 1) (H : Subgroup KA)
    (u : ∀ x, upper x ∈ H) (l : ∀ x, lower x ∈ H) :
    k ∈ H := by
  obtain ⟨w,x,y,z,rfl⟩ := factor_SL k h
  exact H.mul_mem (l w) (H.mul_mem (H.mul_mem (u x) (l y)) (u z))

lemma SL_mem_of_sg (H : Subgroup KA) (c : IsClosed (H : Set KA))
    (m : ∀ γ, sgK γ ∈ H) (k : KA) (h : det k = 1) : k ∈ H := by
  apply SL_mem k h
  · intro x
    refine ZHat.dense_nat.induction_on x ?_ ?_
    · exact c.preimage continuous_upper
    · intro n
      simpa using m (SG.upper n)
  · intro x
    refine ZHat.dense_nat.induction_on x ?_ ?_
    · exact c.preimage continuous_lower
    · intro n
      simpa using m (SG.lower n)

end KA

lemma closure_sgK :
    sgK.range.topologicalClosure = KA.det.ker := by
  apply le_antisymm
  · refine sgK.range.topologicalClosure_minimal ?_ (isClosed_eq KA.continuous_det continuous_const)
    rintro _ ⟨γ,rfl⟩
    exact det_sgK γ
  exact fun k h => KA.SL_mem_of_sg _ sgK.range.isClosed_topologicalClosure
    (fun γ => sgK.range.le_topologicalClosure ⟨γ,rfl⟩) k h

lemma mem_closure_sgK (k : KA) :
    k ∈ closure (Set.range sgK) ↔ KA.det k = 1 := by
  change k ∈ sgK.range.topologicalClosure ↔ _
  rw [closure_sgK]
  rfl

lemma exists_sgK_mem {k : KA} (h : KA.det k = 1)
    {U : Set KA} (m : U ∈ 𝓝 k) : ∃ γ, sgK γ ∈ U := by
  obtain ⟨_,e,γ,rfl⟩ := mem_closure_iff_nhds.mp ((mem_closure_sgK k).mpr h) U m
  exact ⟨γ,e⟩

lemma exists_sgK_res {k : KA} (h : KA.det k = 1) (N : ℕ) [NeZero N] :
    ∃ γ, KA.res N (sgK γ) = KA.res N k :=
  exists_sgK_mem h ((KA.continuous_res N).continuousAt
    ((isOpen_discrete {_}).mem_nhds (Set.mem_singleton _)))

end OAI.NumberTheory.RankCircuits.XL.Auto
