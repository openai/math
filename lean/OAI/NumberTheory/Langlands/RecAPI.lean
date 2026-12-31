module

public import OAI.NumberTheory.Langlands.Param
public import OAI.NumberTheory.Langlands.ArchGL.ModelAPI
public import OAI.NumberTheory.Langlands.Blocks.ParInd
public import OAI.NumberTheory.Langlands.LocalChar
public import OAI.NumberTheory.Langlands.UnitaryDefs

/-!
# The archimedean correspondence: interface

The parametrization of tempered representations, as a correspondence
between unitary parameters and tempered classes.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open Langlands

namespace ArchGL

/-- Results on the archimedean correspondence for tempered representations. -/
class Correspondence : Prop extends Operations, Irreducibility, WellDefined, Injectivity where
  valid {K : Type} [NontriviallyNormedField K]
      [LocalFld K] [IsArch K] {n : ℕ} (P : Param (LocalWeil K)) :
    Valid K n P.archBlocks ↔ P.Unitary ∧ P.dim = n
  archRec_iff {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
      {n : ℕ} (π : HilbDual (MGL n K)) (P : Param (LocalWeil K)) :
    π.ArchRec P ↔ π.ArchTempered ∧ π.archParam = P
  existsUnique {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
      {n : ℕ} (P : Param (LocalWeil K)) (hu : P.Unitary) (hd : P.dim = n) :
    ∃! π : HilbDual (MGL n K), π.ArchRec P
  detUnit {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
      {n : ℕ} {π : HilbDual (MGL n K)} {P} :
    π.ArchRec P → P.detUnit = π.central.comp (LocalWeil.classGeom K)
  detTwist {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
      {n : ℕ} {π : HilbDual (MGL n K)} {P} (χ : LocalChar K) (hu : χ.IsUnitary) :
    π.ArchRec P → (π.detTwist χ hu).ArchRec (P * χ.toParam)
  dual {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
      {n : ℕ} {π : HilbDual (MGL n K)} {P} :
    π.ArchRec P → π.dual.ArchRec P.dual
  trivial {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K] :
    (HilbDual.trivial : HilbDual (MGL 1 K)).ArchRec 1
  line {K : Type} [NontriviallyNormedField K]
      [LocalFld K] [IsArch K] (χ : LocalChar K) (hu : χ.IsUnitary) :
    (ArchGL.line χ).ArchRec χ.toParam
  small {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K] {n : ℕ} (hn : n ≤ 1)
      (π : HilbDual (MGL n K)) :
    π.ArchTempered
  parInd {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
      {n : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)
      {π : ∀ i, HilbRep (MGL (s.size i) K)} {P : ι → Param (LocalWeil K)} :
    (∀ i, (π i).ArchRec (P i)) → (s.parInd π).ArchRec (∑ i, P i)

end ArchGL

namespace HilbDual

open Langlands.ArchGL

variable [Correspondence] {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
    {n : ℕ} {π τ : HilbDual (MGL n K)}

namespace ArchRec
export Correspondence (detTwist dual detUnit)
end ArchRec

namespace ArchTempered

variable (h : π.ArchTempered)
include h

lemma archRec : π.ArchRec π.archParam :=
  (Correspondence.archRec_iff ..).mpr ⟨h, rfl⟩

lemma unitary_archParam : π.archParam.Unitary :=
  ((Correspondence.valid _).mp h.archRec.valid).1

lemma dim_archParam : π.archParam.dim = n :=
  ((Correspondence.valid _).mp h.archRec.valid).2

lemma detUnit_archParam :
    π.archParam.detUnit = π.central.comp (LocalWeil.classGeom K) :=
  h.archRec.detUnit

lemma detTwist (χ : LocalChar K) (hu : χ.IsUnitary) : (π.detTwist χ hu).ArchTempered :=
  (h.archRec.detTwist χ hu).archTempered

lemma archParam_detTwist (χ : LocalChar K) (hu : χ.IsUnitary) :
    (π.detTwist χ hu).archParam = π.archParam * χ.toParam :=
  ((Correspondence.archRec_iff ..).mp (h.archRec.detTwist χ hu)).2

lemma dual : π.dual.ArchTempered :=
  h.archRec.dual.archTempered

lemma archParam_dual : π.dual.archParam = π.archParam.dual :=
  ((Correspondence.archRec_iff ..).mp h.archRec.dual).2

lemma ext (ht : τ.ArchTempered) (he : π.archParam = τ.archParam) : π = τ :=
  (Correspondence.existsUnique _ h.unitary_archParam h.dim_archParam).unique h.archRec
    ((Correspondence.archRec_iff ..).mpr ⟨ht, he.symm⟩)

end ArchTempered

end HilbDual

end OAI.NumberTheory.Langlands
