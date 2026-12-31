module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Parting.Cut
public import OAI.NumberTheory.Langlands.LocalFieldDegree
public import OAI.NumberTheory.Langlands.PlacesGalois

/-!
# Cutting at a finite Galois extension

API for blocks lemma (Paper 8). Enlarge any finite quotient, clearing
projective obstructions while preserving chosen unramified places.
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

variable {F : Type} [Field F] [NumberField F]

@[expose]
def Parting.Unram {A : Type} [Group A] (f : AbsGal F →* A)
    (S : Finset (FinPlace F)) : Prop :=
  ∀ v ∈ S, ∀ g ∈ AbsGal.inertia v.Comp, f (v.loc.galMap g) = 1

class PartingAPI : Prop where
  cut {F : Type} [Field F] [NumberField F]
    {A : Type} [Group A] [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    (f : AbsGal F →* A) (hf : Continuous f)
    (S : Finset (FinPlace F)) (unr : Parting.Unram f S) :
    ∃ (B : Type) (_ : Finite B) (_ : Group B) (_ : TopologicalSpace B)
      (_ : DiscreteTopology B) (p : AbsGal F →* B) (i : B →* A),
      Continuous p ∧ Function.Surjective p ∧ (∀ x, i (p x) = f x) ∧
      Parting.Unram p S ∧ Parting.Splits i

end OAI.NumberTheory.Langlands.GaloisReciprocity
