module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Pier
public import OAI.NumberTheory.Langlands.LatticeModifications.Slow
public import OAI.NumberTheory.Langlands.LatticeModifications.Chorale.Choir
import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Company.Premiere.Finale

/-!
# Session chorus

The choir construction on a single Stage.
-/

public section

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
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]

/-- Frame tags and charges. -/
theorem chorus [HasStucco.{u} S] [U.CI]
    (pier : Pier.{u} f l)
    (slow : f.SlowService.{u} l)
    {b : Audio f C P v}
    (fc : Forecast r b) :
    Chorale.Choir r b := by
  constructor
  intro n _ _ Z tr bk count dom sep
  obtain ⟨_, bk⟩ := bk
  obtain ⟨co⟩ := Company.make bk dom sep
  obtain ⟨⟨k, _⟩⟩ := Fintype.card_pos_iff.mp count
  exact Company.Premiere.bank pier fc slow co ⟨k, k.2⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
