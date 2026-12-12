module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.IntegralEff
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtAction
public import OAI.NumberTheory.Transcendence.MumfordTate.E.TensorOracleDefs

/-!
# Orbit oracle for a cell over ℚ

Interface for the output of effective measurement and extraction.
-/

public section

open AlgebraicGeometry Module

namespace OAI.NumberTheory.Transcendence.Effective

open MumfordTate

class CellOrbitOracle : Prop where
  can : Can (
    ALL (K : IntermediateField ℚ ℂ) [NumberField K],
    getE (finrank ℚ K) ⟶ₑ
    ECELL ℚ X,
    INPUT i,
    ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n],
    finData n ⟶ₑ
    INPUT b : Basis n ℚ (X.HB (Sp.pt (algebraMap ℚ ℂ)) ℚ i),
    ALL _ : X.IntegralBasis _ i b,
    E.TensorOracle (X.etPlus K b))

end OAI.NumberTheory.Transcendence.Effective
