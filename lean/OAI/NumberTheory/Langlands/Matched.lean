module

public import OAI.NumberTheory.Langlands.FieldMask
public import OAI.NumberTheory.Langlands.PlacePt.PointRational
public import OAI.NumberTheory.Langlands.PlacesRational
public import OAI.NumberTheory.Langlands.ParamDefs
public import OAI.NumberTheory.Langlands.QpBar
public import OAI.NumberTheory.Langlands.NormOnAlgebraicClosure
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Matching on the mask

The arithmetic input to packet manufacture at a fixed mask.
Used both before and after full reciprocity.
-/

@[expose] public section
noncomputable section

open Filter Multiplicative

namespace OAI.NumberTheory.Langlands.Reel

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    {ℓ : ℕ} [Fact ℓ.Prime] {S : OpenSubgroup (AbsGal ℚ)}

/-- At a prime, all time-zero displacements preserve the field and act trivially. -/
def Unram (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    (X : FRep (QpBar ℓ) S) (p : Nat.Primes) : Prop :=
  ∀ x : PlacePt K, x.rational = (FinPlace.ratEquiv.symm p : Place ℚ) →
    ∀ k : K, (1, k) ∈ x.D → ∃ h : GalCompact.gal K k ∈ S, X.ρ ⟨_, h⟩ = 1

variable (ι : QpBar ℓ ≃+* ℂ) (w : ℤ)
    (X : FRep (QpBar ℓ) S) (P : Param (galMask K S))

omit [Stabilizers K] in
/-- Matching with uniform arithmetic bounds at one displacement. -/
structure Agrees (E : IntermediateField ℚ (QpBar ℓ)) (d : ℕ)
    (p : Nat.Primes) (t : ℝ) (k : galMask K S) : Prop where
  coeff i : (X.charpoly (galMask.gal K S k)).coeff i ∈ E
  roots : (X.roots (galMask.gal K S k)).map ι =
    (P.roots k).map (fun a => (Real.exp (w*t/2) : ℂ) * a)
  integral {a} (ha : a ∈ X.roots (galMask.gal K S k)) :
    IsIntegral ℤ ((p.val : QpBar ℓ)^d * a)
  pure {a} (ha : a ∈ X.roots (galMask.gal K S k)) (σ : QpBar ℓ ≃+* ℂ) :
    ‖σ a‖ = Real.exp (w*t/2)

/-- Matching on the mask. The integer is **arithmetic weight** (for Frobenius
with positive time), not geometric. -/
structure Matched : Prop where
  continuous : X.IsContinuous
  dim : P.dim = X.dim
  simple : P.Simple
  unram : ∀ᶠ p in cofinite, Unram K X p
  frobs : ∃ (E : IntermediateField ℚ (QpBar ℓ)) (_ : FiniteDimensional ℚ E)
      (d : ℕ), ∀ᶠ p : Nat.Primes in cofinite,
      ∀ x : PlacePt K, x.rational = (FinPlace.ratEquiv.symm p : Place ℚ) →
        ∀ t : ℝ, |t| = Real.log p.val →
          ∀ k : galMask K S, (ofAdd t, (k : K)) ∈ x.D →
            Agrees ι w X P E d p t k


end OAI.NumberTheory.Langlands.Reel

namespace OAI.NumberTheory.Langlands.fieldMask

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)

/-- View a representation on the field mask. -/
abbrev view {L : Type} [Field L] (X : FRep L (AbsGal F)) : FRep L (fieldMask e) :=
  X.comp (toAbs e).toMulEquiv.toMonoidHom

/-- View a parameter on the compact field mask. -/
abbrev compact (P : Param (ZF K e)) : Param (galMask K (fieldMask e)) :=
  (P.comp (ContinuousMonoidHom.inr ..)).comp 
    ⟨(toKF K e).toMulEquiv.toMonoidHom, (toKF K e).continuous⟩

end OAI.NumberTheory.Langlands.fieldMask
