module

public import OAI.NumberTheory.Langlands.Param
public import OAI.NumberTheory.Langlands.FiniteRS.PairDefs
public import OAI.NumberTheory.Langlands.HilbDual.BZIrr
public import OAI.NumberTheory.Langlands.AutoFamily
public import OAI.NumberTheory.Langlands.EulerData.LFuncDefs
public import OAI.NumberTheory.Langlands.PlacesLocal
public import OAI.NumberTheory.Langlands.StdCharacter
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs

/-!
# Local factors and completion for pairs

This is the completed data of `pu:completion`. Intended for everywhere
tempered representations (which, in the end, includes all cusp forms).
The archimedean factors are defined via the archimedean block parameters.
At finite places we use segment formulas and the local functional-equation factors.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {n m : ℕ}

namespace RS

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]
  (π : HilbDual (MGL n K)) (τ : HilbDual (MGL m K))

open Classical in
/-- Local epsilon for the standard character. -/
def pairEpsilon : MerUnits :=
  if h : IsArch K then MerUnits.const (π.archParam * τ.archParam).archEps
  else
    have := (LocalFld.dichotomy K).resolve_left h
    FiniteRS.pairEpsilon (stdCharacter K) π.toIrr τ.toIrr

lemma pairEpsilon_arch [IsArch K] :
    pairEpsilon π τ = MerUnits.const (π.archParam * τ.archParam).archEps :=
  dite_eq_left (inferInstance : IsArch K)

lemma pairEpsilon_nonarch [IsUltrametricDist K] :
    pairEpsilon π τ = FiniteRS.pairEpsilon (stdCharacter K) π.toIrr τ.toIrr :=
  dite_eq_right (not_isArch K)

/-- Epsilon at 1/2 (as a unit; defaults to one). -/
def pairEpsilonHalf : ℂˣ :=
  if h : pairEpsilon π τ (1/2) ≠ 0 then Units.mk0 _ h else 1

end RS

namespace AutoFamily

open _root_.NumberField

variable {F : Type} [Field F] [NumberField F]
  (π : AutoFamily F n) (τ : AutoFamily F m)

/-- Local conductor exponent at a finite place. -/
def pairConductor (v : FinPlace F) : ℤ :=
  FiniteRS.pairConductor (π (.finite v)).toIrr (τ (.finite v)).toIrr

/-- Rankin–Selberg data of a pair. -/
def pair : EulerData F where
  roots v := FiniteRS.pairRoots (π (.finite v)).toIrr (τ (.finite v)).toIrr
  arch v := ((π (.infinite v)).archParam * (τ (.infinite v)).archParam).shifts
  conductor := |(discr F : ℝ)| ^ (n*m) *
    ∏ᶠ v : FinPlace F, (v.q : ℝ) ^ π.pairConductor τ v
  conductor_pos := by
    refine mul_pos (pow_pos ?_ _) ?_
    · exact abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero F))
    · exact finprod_induction (0 < ·) zero_lt_one (fun _ _ => mul_pos)
        (fun v => zpow_pos (Nat.cast_pos.mpr v.q_pos) _)

def pairRootNumber : ℂˣ :=
  ∏ᶠ v, RS.pairEpsilonHalf (π v) (τ v)

lemma pair_roots (v) : (π.pair τ).roots v =
    FiniteRS.pairRoots (π (.finite v)).toIrr (τ (.finite v)).toIrr := rfl

lemma pair_arch (v) : (π.pair τ).arch v =
    ((π (.infinite v)).archParam * (τ (.infinite v)).archParam).shifts := rfl

lemma pair_conductor : (π.pair τ).conductor =
    |(discr F : ℝ)| ^ (n*m) * ∏ᶠ v : FinPlace F, (v.q : ℝ) ^ π.pairConductor τ v := rfl

end AutoFamily
end OAI.NumberTheory.Langlands
