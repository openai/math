module

public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.GroupRingAction
import Mathlib.Algebra.Polynomial.Eval.Subring
import OAI.NumberTheory.Transcendence.Deep.Gauss.Core
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Unit orbit criterion for étale reduction
-/

public section

namespace OAI.NumberTheory.Vojta.Geometry.DlogIsometry

open MulAction Polynomial

/-- If all conjugates are integral and distinct from the distinguished
root after reduction (except actual equalities), then the orbit polynomial
gives an integral relation with unit derivative. -/
theorem orbit_etale {N : Type*} [Field N] (w : AbsoluteValue N ℝ)
    (hw : IsNonarchimedean w) (K : Type*) [Field K] [Algebra K N]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G N]
    (hfix : ∀ x, (∀ g : G, g • x = x) → x ∈ Set.range (algebraMap K N))
    (a : N) (ha : ∀ g : G, w (g • a) ≤ 1)
    (hunit : ∀ g : G, a ≠ g • a → w (a - g • a) = 1) :
    ∃ p : K[X], aeval a p = 0 ∧
      (∀ i, w (algebraMap K N (p.coeff i)) ≤ 1) ∧ w (aeval a (derivative p)) = 1 := by
  classical
  let := Fintype.ofFinite G
  obtain ⟨p, hp : p.map _ = prodXSubSMul G N a⟩ :=
    (mem_map_range (p := prodXSubSMul G N a) (algebraMap K N)).mpr (fun n =>
      hfix _ (fun g => prodXSubSMul.coeff G N a g n))
  let x := ofQuotientStabilizer G a
  have eq : prodXSubSMul G N a = ∏ g, (X - C (x g)) := rfl
  refine ⟨p, by rw [aeval_def, ← eval_map, hp, prodXSubSMul.eval], ?_, ?_⟩
  · let O := (OAI.NumberTheory.Transcendence.Gauss.toValuation w hw).valuationSubring
    have hx (g) : x g ∈ O := QuotientGroup.induction_on g ha
    let q : O[X] := ∏ g, (X - C (⟨x g, hx g⟩ : O))
    have hq : q.map (algebraMap O N) = prodXSubSMul G N a := by
      simp only [q, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, eq]
      rfl
    intro n
    rw [← coeff_map, hp, ← hq, coeff_map]
    exact (q.coeff n).property
  · rw [aeval_def, ← eval_map, ← derivative_map, hp, eq]
    let e : G ⧸ stabilizer G a := QuotientGroup.mk (1 : G)
    have he : x e = a := one_smul G a
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e), he]
    simp only [derivative_mul, derivative_X_sub_C, one_mul, eval_add, eval_mul,
      eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero, eval_prod, map_prod]
    apply Finset.prod_eq_one
    intro g hg
    have hn : g ≠ e := (Finset.mem_erase.mp hg).1
    have hn' : a ≠ x g := he ▸ ((injective_ofQuotientStabilizer G a).ne hn.symm)
    obtain ⟨h, hh : h • a = x g⟩ := ofQuotientStabilizer_mem_orbit G a g
    rw [← hh] at hn' ⊢
    exact hunit h hn'

end OAI.NumberTheory.Vojta.Geometry.DlogIsometry
