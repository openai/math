module

public import OAI.NumberTheory.Langlands.Jordan.Defs
public import OAI.NumberTheory.Langlands.IsBC.AlgebraBasic
import OAI.NumberTheory.Langlands.FieldSubmodule
import OAI.NumberTheory.Langlands.IsBCTensor

/-!
# Stability of nullity under scalar extension
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Jordan

variable {k l : Type} [Field k] [Field l] {σ : k →+* l}
  {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module k V] [Module l W]
  {A : Module.End k V} {B : Module.End l W}

theorem nullity_of_isBC {f : V →ₛₗ[σ] W} (hf : IsBC f) (h : ∀ v, B (f v) = f (A v))
    (x : k) (n : ℕ) :
    nullity B (σ x) n = nullity A x n := by
  have e (v : V) : ((B - σ x • 1) ^ n) (f v) = f (((A - x • 1) ^ n) v) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, ih]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
        h, map_sub, map_smulₛₗ]
  rw [nullity, nullity, Module.End.genEigenspace_nat, Module.End.genEigenspace_nat]
  let := σ.toAlgebra
  exact (IsBC.fromTensor (R := k) (S := l)
    (hf.restrict_field (hf.spanMap_ker_field hf e))).finrank_eq.symm.trans
      Module.finrank_baseChange

variable (l) [Algebra k l]

theorem nullity_baseChange (A : Module.End k V) (x : k) (n : ℕ) :
    nullity (A.baseChange l) (algebraMap k l x) n = nullity A x n :=
  nullity_of_isBC (isBC_extendSL ..) (fun _ => LinearMap.baseChange_tmul ..) x n

end OAI.NumberTheory.Langlands.Jordan
