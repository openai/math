module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.TemperAPI
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Dictionary
public import OAI.NumberTheory.Langlands.EulerData.LocalFactor
public import OAI.NumberTheory.Langlands.RS.Gamma
public import OAI.NumberTheory.Langlands.Param.ArchGammaDefs
public import OAI.NumberTheory.Langlands.LocalChar
public import OAI.NumberTheory.Langlands.MGL

/-!
# Internal interfaces in the proof of pu:main

* `ArchShift` (automation of local gamma twist) is a property needed
  of archimedean Rankin–Selberg theory.
* `Analytic` will come from Paper 3.
* `GammaLaw` is the result of isolating local gamma factors.
* `FindDict`, `FindArch` will result from the gamma law and imply
  temperedness and detection.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PuProof

open Langlands

open _root_.NumberField

def ArchShift : Prop :=
  ∀ {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsArch L]
    {n m : ℕ} [NeZero n] [NeZero m]
    (π : HilbDual (MGL n L)) (τ : HilbDual (MGL m L))
    (z : ℂ) (_hz : z.re = 0) (hu : (LocalChar.normPow L z).IsUnitary),
    ArchRS.pairGamma (π.detTwist _ hu) τ = (ArchRS.pairGamma π τ).translate z

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [FullLocal K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F} {N : ℕ∞}

/-- The reflected ratio of local L-factors. -/
def ratio (D : EulerData F) (v : Place F) : MerUnits :=
  (D.bar.localFactor v).reflect 1 / D.localFactor v

variable (K ι N)

def Analytic : Prop :=
  ∀ X : URep.Class (ZF K ι), X.euler.HasContinuation ∧ ∃ ε, X.euler.HasFE ε

variable [HasCoeff K]

/-- Pair gamma divisors match geometric L-data. -/
structure GammaLaw : Prop where
  pair {n m : ℕ} [NeZero n] [NeZero m] (hn : n ≤ N) (hm : m ≤ N)
    (π : UCusp F n) (τ : UCusp F m) (v) (s : ℂ) :
    (RS.pairGamma (π.loc v) (τ.loc v)).ord s =
      (ratio (coeff K ι π * coeff K ι τ).euler v).ord s
  arch {n m : ℕ} [NeZero n] [NeZero m] (hn : n ≤ N) (hm : m ≤ N)
    (π : UCusp F n) (τ : UCusp F m) (v : InfinitePlace F)
    (χ : LocalChar v.Comp) (hχ : χ.IsUnitary) (s : ℂ) :
    (ArchRS.pairGamma ((π.loc (.infinite v)).detTwist χ hχ)
        (τ.loc (.infinite v))).ord s =
      ((coeff K ι π * coeff K ι τ).toParam.comp (Prolong.std K ι v).locInf *
        χ.toParam).archGamma.ord s

variable {K ι} in
/-- Finite-place matches set up by the global assignment of coefficients. -/
inductive Match {v : FinPlace F} (P : Prolong K ι v) :
    BZ.Irr v.Comp → Param (P.W × SU2) → Prop
  | loc {n : ℕ} [NeZero n] (hn : n ≤ N) (π : UCusp F n) :
      Match P (π.loc (.finite v)).toIrr ((coeff K ι π).toParam.comp P.locFin)

def FindDict : Prop :=
  ∀ (v : FinPlace F) (P : Prolong K ι v),
    ∃ M, Dictionary N (Match N P) M

def FindArch : Prop :=
  ∀ {n : ℕ} [NeZero n], n ≤ N → ∀ (π : UCusp F n)
    (v : InfinitePlace F) (P : Prolong K ι v),
    (π.loc (.infinite v)).ArchRec ((coeff K ι π).toParam.comp P.locInf)

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PuProof
