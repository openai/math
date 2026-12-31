module

public import OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice
public import OAI.NumberTheory.Langlands.LatticeModifications.Station.KitSplit
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesBook
public import OAI.NumberTheory.Langlands.LatticeModifications.CapsuleBook

/-!
# Concrete box office

Validity predicate here only checks that the normalization works; in
particular it doesn't imply that boxes are sharp.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands


set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  [Serre.Available.{u}] {U : UFrame I}

def Station.counter (r : Station I l y) (q : ∀ i, Vocalist R p (C i)) (g : Gears)
    (P : Reserve) (v : Viewport U) : BoxOffice C r v where
  aerial A := (r.capsule (fun i => (q i).vox) g P A).aerial
  split h := ⟨fun i => (r.bundleMerge (q i) P h i).inv⟩
  valid A := (r.capsule (fun i => (q i).vox) g P A).Valid U
  surface A h := ((r.capsule _ g P A).book h v).book.surface

end OAI.NumberTheory.Langlands.LatticeModifications
