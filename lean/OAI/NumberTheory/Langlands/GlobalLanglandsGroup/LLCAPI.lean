module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LLCDefs
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.FormalAPI
public import OAI.NumberTheory.Langlands.BZ.Transport
public import OAI.NumberTheory.Langlands.Param.CorrectionDefs

/-!
# Finite local correspondence theorem statement

P6 loc:main, finite local theorem. Global compatibility separate.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open Langlands

open Langlands.BZ Langlands.FiniteRS

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

/-- Parameter epsilon (for ψ ≠ 1), including the monodromy determinant. -/
@[expose] def parameterEpsilon (ψ : AddCharacter K) (P : Param (LocalWeil K × SU2)) : MerUnits :=
  weilEpsilon ψ P.weilPart * P.monodromyCorrection

variable (K)

/-- Canonicity: unique epsilon and unique correspondence (via the
supercuspidal characterization). -/
structure Canonical : Prop where
  epsilon {ψ : AddCharacter K} (hψ : ψ ≠ 1) : ∃! e, IsWeilEpsilon ψ e
  sc : ∃! r : ScRec K, r.Good

/-- Finite local correspondence theorem. -/
class LocalReciprocityGL : Prop where
  canonical (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] :
    Canonical K
  isRec (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] :
    IsRec (localRec (K := K))
  epsilon {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {ψ : AddCharacter K} (hψ : ψ ≠ 1) (π τ : Irr K) :
    parameterEpsilon ψ (localRec π * localRec τ) = pairEpsilon ψ π τ
  induction_dim_zero {K L : Type}
    [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
    (f : ClosureHom K L) (hf : Continuous f.base)
    {ψ : AddCharacter K} (hψ : ψ ≠ 1) {φ : AddCharacter L}
    (h : ∀ x, φ x = ψ (f.base.algebraTrace x))
    {P Q : Param (LocalWeil L)} (hd : P.dim = Q.dim) :
    weilEpsilon ψ (P.ind (LocalWeil.map f hf)) / weilEpsilon ψ (Q.ind (LocalWeil.map f hf)) =
      weilEpsilon φ P / weilEpsilon φ Q
  transport {K L : Type}
    [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
    (e : ContinuousRingEquiv K L) (f : ClosureHom K L) (hf : Continuous f.base)
    (h : ∀ x, e x = f.base x) (π : Irr K) :
    localRec (π.transport e) =
      (localRec π).comp ((LocalWeil.map f hf).prodMap (.id _))

variable {K}

lemma Canonical.isWeilEpsilon (h : Canonical K) {ψ : AddCharacter K} (hψ : ψ ≠ 1) :
    IsWeilEpsilon ψ (weilEpsilon ψ) :=
  isWeilEpsilon_of_exists (h.epsilon hψ).exists

lemma Canonical.localRec_eq (h : Canonical K) {r : ScRec K} (hr : r.Good) :
    localRec = r.extend := by
  obtain ⟨r', hr', e⟩ := localRec_spec h.sc.exists
  rwa [h.sc.unique hr' hr] at e

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
