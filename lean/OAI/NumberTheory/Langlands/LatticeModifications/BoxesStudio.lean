module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crafts
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet
public import OAI.CategoryTheory.Langlands.WindowTensor

/-!
# Broadcast testing across scalar evaluations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands


universe u

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
    {I : Type u} {y : ℕ → S.QuakeShape}

inductive Station.ReelTest (r : Station I l y) (U : UFrame I)
    (f : Fleet R p) : r.Assays where
  | tape {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
      [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
      [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
      [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]
      {D : ∀ i, Vox R p (C i)} {k X E}
      (hD : ∀ i, f.has (D i)) (h : r.TapeTests U D k X E) :
      Station.ReelTest r U f k X E

def Fleet.Studio (f : Fleet R p) (l : S.Scope p) : Prop :=
  ∀ {I : Type u} (U : UFrame I) [U.CI] {y : ℕ → S.QuakeShape}
  (r : Station I l y), r.Chisel U (r.ReelTest U f)

end OAI.NumberTheory.Langlands.LatticeModifications
