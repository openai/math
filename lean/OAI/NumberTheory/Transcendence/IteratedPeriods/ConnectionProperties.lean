module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.RegularSingularConnection
public import Mathlib.RingTheory.Kaehler.Basic

/-!
# Connection matrices on affine bases

Griffiths transversality requires the covariant derivative to lower the
Hodge filtration by at most one after any base change. Regular singularity
is tested by logarithmic lattices along curves.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open KaehlerDifferential Matrix IsLocalRing

variable (E A : Type) [CommRing E] [CommRing A] [Algebra E A] {n : Type} [Fintype n]

variable {E A} in
/-- Connection on sections, in a frame. -/
def connectionOnSections (ω : Matrix n n Ω[A⁄E]) (v : n → A) (i : n) : Ω[A⁄E] :=
  D E A (v i) + ∑ j, v j • ω i j

/-- Griffiths transversality.

On an A-algebra R, for sections v fixed by the p projector,
∇v is fixed by the (p−1) projector. This says it lies in
one-forms tensored with that subbundle, by direct summand. -/
def IsGriffithsTransverse (ω : Matrix n n Ω[A⁄E]) (F : ℤ → Matrix n n A) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra E R] [Algebra A R] [IsScalarTower E A R]
    (p : ℤ) (v : n → R), (F p).map (algebraMap A R) *ᵥ v = v →
    let u := connectionOnSections (ω.map (KaehlerDifferential.map E E A R)) v
    ∀ i, ∑ j, algebraMap A R (F (p-1) i j) • u j = u i

variable {E A} in
/-- Covariant derivative after pullback to an A-algebra K. -/
def pullbackConnection {K : Type} [CommRing K] [Algebra E K] [Algebra A K] [IsScalarTower E A K]
    (ω : Matrix n n Ω[A⁄E]) (δ : Derivation E K K) (v : n → K) : n → K :=
  δ ∘ v + (ω.map (δ.liftKaehlerDifferential ∘ KaehlerDifferential.map E E A K)) *ᵥ v

/-- Regular singularity by all curve tests (including conjugates,
i.e., arbitrary map from the coefficient ring E into ℂ;
see V.RS.Spec). -/
def HasRegularSingularities (ω : Matrix n n Ω[A⁄E]) : Prop :=
  ∀ [Algebra E ℂ] (O K : Type)
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℂ O] [Algebra.EssFiniteType ℂ O]
    [Field K] [Algebra ℂ K] [Algebra O K]
    [IsFractionRing O K] [IsScalarTower ℂ O K]
    [Algebra E K] [Algebra A K] [IsScalarTower E A K] [IsScalarTower E ℂ K]
    (_ : Function.Surjective (algebraMap ℂ (ResidueField O))),
    RegularSingularConnection.HasUniformizerDerivations O K ∧ RegularSingularConnection.HasStableLattice O
      (fun δ : Derivation ℂ K K => pullbackConnection ω (δ.restrictScalars E))

end OAI.NumberTheory.Transcendence.IteratedPeriods
