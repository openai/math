module

public import OAI.NumberTheory.Langlands.Mills
public import OAI.NumberTheory.Langlands.LatticeModifications.Drum
public import OAI.NumberTheory.Langlands.LatticeModifications.Plinth.Germs
public import OAI.NumberTheory.Langlands.LatticeModifications.Staff
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Pays
public import OAI.CategoryTheory.Langlands.Reduction

/-!
# Raw appender pricing
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter FieldSetup Rates _root_.Topology

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type*}
variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, SemTensor (C i)]

namespace Stand

variable {Z : Finset ℕ} (r : Station I l y) (A : Badges) (B : Stand r.v Z)

/-- Job sites additionally attained in slot k. -/
def arrived (k : Z) (β : I → ℝ) (z : S.Pegboard Z → ℝ) (radius : I → ℝ) :
    Set (Σ i, r.poses A i) :=
  B.jobs r A β z ∩ { P | ∀ h : (k : ℕ) ∈ A.slots,
    P.2.pair ⟨k,h⟩ ∈ (B.atSlot k).germs β (Function.curry z k) radius P.1 }

end Stand

namespace Drum

open CategoryTheory.Langlands

variable {Z : Finset ℕ}

/-- Price the notes at all attained test sites (radius `little`), lag-free.
The radius can be picked once before tolerances.
Accuracy at a common tolerance suffices regardless of arity. -/
def Hums (U : UFrame I) (r : Station I l y)
    (D : ∀ i, Vox R p (C i))
    (A : Badges) (B : Stand r.v Z)

    (d : Drum S I) (k : Z)
    (β : I → ℝ) (n : d.Note A)
    (zone : Set (S.Pegboard Z → ℝ)) (fee : (S.Pegboard Z → ℝ) → ℝ) : Prop :=
  ∃ little : I → ℝ, (∀ i, 0 < little i) ∧
  ∀ L > (0 : ℝ), ∀ ε > (0 : ℝ),
  ∀ᶠ i in U.f,
  ∀ {ι : Type} [Fintype ι] (x : ι → r.poses A i) (z : ι → S.Pegboard Z → ℝ),
    (∀ j, z j ∈ zone) →
    (∀ j, ⟨i,x j⟩ ∈ B.arrived r A k β (z j) little) →
    let fees := fun j => β i * fee (z j)
    Pays (β i * L) (fun j => genRed (β i * L) (d.pin r (D i) i ((x j).pair ⟨_,n.2⟩) n))
      ((d.micro r i).leafTail 0) fees fees ((d.micro r i).leafTail 0 * β i * ε)

end Drum
end OAI.NumberTheory.Langlands.LatticeModifications
