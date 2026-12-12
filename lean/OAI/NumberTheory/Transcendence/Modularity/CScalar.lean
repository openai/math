module

public import OAI.NumberTheory.Transcendence.Modularity.Base
public import OAI.NumberTheory.Transcendence.Arith.Local.Basic
public import Mathlib.RingTheory.Flat.Localization

/-!
# p-adic scalars via ιp

`open scoped OAI.NumberTheory.Transcendence.Modularity.CScalar` to activate
ℂ as algebra over ℤp, ℚp, ℚp-bar, O-bar. No topological implications.

Of course, as the p-adic action is via an arbitrary embedding, care is
needed if using this together with another scalar convention on ℂ.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.CScalar

open Arith.Local

variable (p : ℕ) [Fact p.Prime]

scoped instance : Algebra (Qpbar p) ℂ :=
  (ιp ⟨p,Fact.out⟩).toRingHom.toAlgebra

scoped instance : Algebra ℚ_[p] ℂ :=
  ((algebraMap (Qpbar p) ℂ).comp (algebraMap ℚ_[p] (Qpbar p))).toAlgebra

scoped instance : Algebra ℤ_[p] ℂ :=
  ((algebraMap ℚ_[p] ℂ).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra

scoped instance : Algebra (integers (Qpbar p)) ℂ :=
  ((algebraMap (Qpbar p) ℂ).comp (algebraMap _ (Qpbar p))).toAlgebra

scoped instance : IsScalarTower ℤ_[p] ℚ_[p] ℂ :=
  .of_algebraMap_eq fun _ => rfl

scoped instance : IsScalarTower ℚ_[p] (Qpbar p) ℂ :=
  .of_algebraMap_eq fun _ => rfl

scoped instance : IsScalarTower ℤ_[p] (Qpbar p) ℂ :=
  .of_algebraMap_eq fun _ => rfl

scoped instance : IsScalarTower (integers (Qpbar p)) (Qpbar p) ℂ :=
  .of_algebraMap_eq fun _ => rfl

scoped instance : IsScalarTower ℤ_[p] (integers (Qpbar p)) ℂ :=
  .of_algebraMap_eq fun _ => rfl

open scoped nonZeroDivisors

scoped instance : Module.Flat ℤ_[p] ℂ :=
  have : Module.Flat ℤ_[p] ℚ_[p] := IsLocalization.flat _ ℤ_[p]⁰
  Module.Flat.trans _ ℚ_[p] _

scoped instance : Module.Flat (integers (Qpbar p)) ℂ :=
  have : Module.Flat (integers (Qpbar p)) (Qpbar p) :=
    IsLocalization.flat _ (integers (Qpbar p))⁰
  Module.Flat.trans _ (Qpbar p) _

lemma algebraMap_qpbar (p : Nat.Primes) :
    algebraMap (Qpbar p) ℂ = (ιp p).toRingHom := rfl

lemma algebraMap_zp (p : Nat.Primes) :
    algebraMap ℤ_[p] ℂ = (ιp p).toRingHom.comp (algebraMap ℤ_[p] (Qpbar p)) := rfl

end OAI.NumberTheory.Transcendence.Modularity.CScalar
