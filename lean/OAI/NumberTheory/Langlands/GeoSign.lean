module

public import OAI.NumberTheory.Langlands.FRep.H0
public import OAI.NumberTheory.Langlands.FRep.Res
public import OAI.NumberTheory.Langlands.PlacesGalois
public import OAI.NumberTheory.Langlands.ArchGalois
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Complex conjugation at an infinite place
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Langlands _root_.NumberField

variable {F : Type} [Field F] [NumberField F]

namespace OAI.NumberTheory.Langlands.NumberField.InfinitePlace
open scoped _root_.NumberField.InfinitePlace

/-- Complex conjugation in the chosen localization, trivial for complex places. -/
def galConj (v : InfinitePlace F) : AbsGal F :=
  v.loc.galMap (AbsGal.archConj v.Comp)

lemma galConj_sq (v : InfinitePlace F) : v.galConj ^ 2 = 1 := by
  rw [pow_two, galConj, ← map_mul]
  nth_rw 1 [← AbsGal.arch_inv (AbsGal.archConj v.Comp)]
  rw [inv_mul_cancel, map_one]

end OAI.NumberTheory.Langlands.NumberField.InfinitePlace

namespace OAI.NumberTheory.Langlands.FRep

variable {k : Type} [Field k]
  (X : FRep k (AbsGal F)) (v : InfinitePlace F)

/-- Dimension of complex conjugation invariants. -/
abbrev plusDim : ℕ := (X.galRes v.loc).h0

/-- Dimension of complex conjugation anti-invariants. -/
def minusDim : ℕ := Module.finrank k (Module.End.eigenspace (X.ρ v.galConj) (-1))

end OAI.NumberTheory.Langlands.FRep
