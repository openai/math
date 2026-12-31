module

public import OAI.NumberTheory.Langlands.BZ.Blocks
public import OAI.NumberTheory.Langlands.Param.BlockDefs
public import OAI.NumberTheory.Langlands.FiniteTime
public import OAI.NumberTheory.Langlands.LocalChar
public import OAI.NumberTheory.Langlands.LocalWeil.Degree

/-!
# Weak correspondence datum on supercuspidals

This is the output of P6 through loc:occurrence for a fixed choice of
number field and finite place; construction at loc:classification.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open Langlands

open Langlands.BZ

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

/-- A correspondence on unitary supercuspidals, preserving dimension, dual,
unitary twists and determinant. No epsilon requirement yet. -/
structure ScRec where
  equiv : UPCusp K ≃ UDual (LocalWeil K)
  dim (σ : UPCusp K) : (equiv σ).dim = σ.rank
  dual (σ : UPCusp K) : (equiv σ.dual).toParam = (equiv σ).toParam.dual
  twist (σ : UPCusp K) (χ : LocalChar K) (hχ : χ.IsUnitary) :
    (equiv (σ.twist χ)).toParam =
      (equiv σ).toParam * χ.toParam
  det (σ : UPCusp K) (w : LocalWeil K) :
    (equiv σ).toParam.det w = σ.toIrr.central (LocalWeil.classGeom K w)

variable {K}

namespace ScRec

@[ext] theorem ext {r s : ScRec K} (h : ∀ σ, r.equiv σ = s.equiv σ) : r = s := by
  have : r.equiv = s.equiv := Equiv.ext h
  cases r; cases s; cases this; rfl

variable (r : ScRec K)

/-- Image of a segment. -/
def block (s : Seg K) : Param (LocalWeil K × SU2) :=
  Param.block (r.equiv s.base) s.exp s.ht

/-- Extension by the Langlands classification. -/
def extend (π : Irr K) : Param (LocalWeil K × SU2) :=
  (π.blocks.map r.block).sum

end ScRec
end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
