module

public import OAI.NumberTheory.Langlands.WD.Defs
public import OAI.NumberTheory.Langlands.LocalWeil.Degree
public import OAI.NumberTheory.Langlands.QpBar

/-!
# WD realization of local Galois representations

This module sets up the *data* assumed whenever local WD is used.
Laws are separate hypotheses, including characterization of actual
realization; all to be instantiated later.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

/-- Data for local WD realization. -/
class LocalWDData where
  /-- The Weil–Deligne representation of a geometric local Galois representation.
  Arithmetic Frobenius convention; **not** Frobenius-semisimplified.
  (Placeholder if not geometric.) -/
  localWD {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {p : ℕ} [Fact p.Prime]
    (X : FRep (QpBar p) (AbsGal K)) : WD (QpBar p) (LocalWeil K)
  /-- Morphism of WD representations induced by an intertwiner.
  Again use only on geometric inputs. -/
  localWDMap {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {p : ℕ} [Fact p.Prime]
    (X : FRep (QpBar p) (AbsGal K)) {Y : FRep (QpBar p) (AbsGal K)}
    (f : X.Hom Y) : (localWD X).Hom (localWD Y)

namespace FRep

export LocalWDData (localWD localWDMap)

end FRep
end OAI.NumberTheory.Langlands

