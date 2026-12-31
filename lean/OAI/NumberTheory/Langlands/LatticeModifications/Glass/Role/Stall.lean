module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role
public import OAI.NumberTheory.Langlands.LatticeModifications.Staff
public import OAI.NumberTheory.Langlands.LatticeModifications.Tariff

/-!
# Aligned with a stand
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}

structure Stall (X : Role U r) (N : Stand r.v Z) : Prop where
  active : X.active
  good : N.Good U r.v0.tariff
  staff : N.Staffed r X.A U

lemma Stall.slots {X : Role U r} {N : Stand r.v Z} (h : X.Stall N) : X.A.slots = Z :=
  h.staff.1

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role
