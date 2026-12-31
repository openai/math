module

public import OAI.NumberTheory.Langlands.LatticeModifications.Swept
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet

/-!
# Uniform sweep law
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

open Rates Filter

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}

universe u

def Fleet.SweepLaw (f : Fleet R p) : Prop :=
  ∀ {Leg : Type} [Fintype Leg] {c : ClockData Leg} {h : Chassis c}
    {I : Type u} {U : UFrame I} {ι : I → Type} [∀ i, Fintype (ι i)]
    {J : ∀ i, ι i → LeafJob h} (_ : FastJobs U J)
    {α c₀ ε : ℝ} (_ : 0 < α) (_ : α ≤ 1 / 4) (_ : 0 ≤ c₀) (_ : 0 < ε),
    ∀ᶠ i in U.f, ∀ {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
      [LocalCore C] [SemTensor C] [TailTensor C] {D : Vox R p C}, f.has D →
      Swept D (J i) α c₀ ε

end OAI.NumberTheory.Langlands.LatticeModifications
