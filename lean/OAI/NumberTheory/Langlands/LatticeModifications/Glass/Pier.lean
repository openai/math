module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Antenna
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Pearl
public import OAI.NumberTheory.Langlands.LatticeModifications.OrthoTint
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Art

/-!
# Core inputs for a slot
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

open CategoryTheory.Langlands

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U} [Serre.Available.{u}]

/-- Slot geometry service API, as needed before clearance. -/
structure Pier (f : Fleet R p) (l : S.Scope p) : Prop where
  ok : S.OkLie
  ahead (q : l.Quake) : q.Ahead
  studio : f.Studio.{u} l
  ends : f.Ends.{u} l
  gems : f.Gems.{u} l
  tint : f.Tint.{u} l

namespace Role

omit [Serre.Available] [GenericKit.{0}] [VelocityKit.{0}] in
lemma factor_step {X : Role U r} {a : Badge}
    (mem : a ∈ X.A) (s) (g : ℝ) :
    X.factor (s + Pi.single a g) = X.factor s * Real.exp (-g) := by
  rw [factor, factor, ← Real.exp_add]
  simp [Pi.single_apply, Finset.sum_add_distrib, mem]
  abel

end Role

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
