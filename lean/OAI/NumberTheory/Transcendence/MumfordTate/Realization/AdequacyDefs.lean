module

public import OAI.NumberTheory.Transcendence.MumfordTate.Padic.Defs
public import OAI.NumberTheory.Transcendence.Groups.VecSpan

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

open MumfordTate Deep Matrix

variable {K : IntermediateField ℚ ℂ} [NumberField K]
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

/-- A rational subspace together with a de Rham subspace,
compatible with all structures. -/
structure RealizationSubspace (X : Sys K n)
    (B : Submodule ℚ (n → ℚ)) (D : Submodule K (n → K)) : Prop where
  hod (h) : MatStable (X.T (.hod h)).val (vecSpan (algebraMap ℚ ℂ) B)
  et (p : Nat.Primes) (σ) :
    MatStable (X.rhoAdic p σ).val (vecSpan (algebraMap ℚ ℚ_[p]) B)
  arch : (vecSpan (algebraMap ℚ ℂ) B).map X.P.val.mulVecLin =
    vecSpan (algebraMap K ℂ) D
  pad (p : Nat.Primes) (ι) :
    (vecSpan (algebraMap ℚ (BD p)) B).map (X.ppD p ι).val.mulVecLin =
      vecSpan (toBD K ι) D

/-- A rational map together with a de Rham map,
compatible with all structures. -/
structure RealizationHom (X : Sys K n) (Y : Sys K m)
    (B : Matrix m n ℚ) (D : Matrix m n K) : Prop where
  hod (h) : B.map (algebraMap ℚ ℂ) * (X.T (.hod h)).val =
    (Y.T (.hod h)).val * B.map (algebraMap ℚ ℂ)
  et (p : Nat.Primes) (σ) :
    B.map (algebraMap ℚ ℚ_[p]) * (X.rhoAdic p σ).val =
      (Y.rhoAdic p σ).val * B.map (algebraMap ℚ ℚ_[p])
  arch : D.map (algebraMap K ℂ) * X.P.val =
    Y.P.val * B.map (algebraMap ℚ ℂ)
  pad (p : Nat.Primes) (ι) :
    D.map (toBD K ι) * (X.ppD p ι).val =
      (Y.ppD p ι).val * B.map (algebraMap ℚ (BD p))

/-- `IsSub` and `IsHom` encode exactly the simultaneous realization
conditions. Betti spaces and maps are uniquely recovered from their
complexifications, and then de Rham spaces and maps uniquely determined. -/
structure AdequacyTheorem : Prop where
  sub {K : IntermediateField ℚ ℂ} [NumberField K]
    {n : Type} [DecidableEq n] [Fintype n]
    {X : Sys K n} (hx : X.IsDeRham) (U : Submodule ℂ (n → ℂ)) :
    X.IsSub U ↔ ∃ B D, X.RealizationSubspace B D ∧ vecSpan (algebraMap ℚ ℂ) B = U
  hom {K : IntermediateField ℚ ℂ} [NumberField K]
    {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    {X : Sys K n} {Y : Sys K m} (hx : X.IsDeRham) (hy : Y.IsDeRham)
    (f : Matrix m n ℂ) :
    X.IsHom Y f ↔ ∃ B D, X.RealizationHom Y B D ∧ B.map (algebraMap ℚ ℂ) = f

end OAI.NumberTheory.Transcendence.Groups.RSys
