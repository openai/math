module

public import OAI.NumberTheory.Langlands.SatakeEq.Newton
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Common eigen-equations for Satake powers

Apply commutative Newton identities modulo the annihilator of one vector.
-/

public section

open Polynomial

namespace OAI.NumberTheory.Langlands.SatakeEq

open Extensions

variable {A M : Type*} [CommRing A] [Algebra ℂ A]
  [AddCommGroup M] [Module ℂ M]
  (r : A →ₐ[ℂ] Module.End ℂ M) (x : M)

private def ann : Ideal A where
  carrier := {a | (r a) x = 0}
  add_mem' {a b} ha hb := by
    change (r (a + b)) x = 0
    rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
  zero_mem' := by
    change (r 0) x = 0
    rw [map_zero, LinearMap.zero_apply]
  smul_mem' c a ha := by
    change (r (c * a)) x = 0
    rw [map_mul, Module.End.mul_apply, ha, map_zero]

variable {n : ℕ} (s : Multiset ℂ) (u : Fin n → Aˣ)

theorem action_recurrence (hc : s.card = n) (hz : 0 ∉ s)
    (h : ∀ k : ℕ, 0 < k → k ≤ n →
      ∑ i, r ((u i : A) ^ k) x = s.powerSum k • x) :
    (∀ i, aeval (r (u i)) (poly s) x = 0) ∧
    (∀ k : ℤ, ∑ i, r (Units.val (u i ^ k)) x = s.zpowerSum k • x) := by
  let p := Ideal.Quotient.mkₐ ℂ (ann r x)
  let f := Units.map p.toMonoidHom
  have m (a : A) : p a = 0 ↔ r a x = 0 := Ideal.Quotient.eq_zero_iff_mem
  have t (a : Fin n → A) (z : ℂ) :
      (∑ i, p (a i)) = algebraMap ℂ _ z ↔ ∑ i, r (a i) x = z • x := by
    rw [← map_sum, ← p.commutes, ← sub_eq_zero, ← map_sub, m,
      map_sub, LinearMap.sub_apply, sub_eq_zero, r.commutes,
      map_sum, LinearMap.sum_apply]
    rfl
  have d : PowerData s (fun i ↦ f (u i)) := by
    refine ⟨hc, hz, fun k h₁ h₂ ↦ ?_⟩
    simpa only [map_pow] using! (t _ _).mpr (h k h₁ h₂)
  constructor
  · intro i
    rw [aeval_algHom_apply, ← m, ← aeval_algHom_apply]
    exact d.annihilates i
  · intro k
    exact (t _ _).mp (by simpa only [← map_zpow] using! d.zpower k)

end OAI.NumberTheory.Langlands.SatakeEq
