module

public import OAI.NumberTheory.Transcendence.MumfordTate.E.EffectiveDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.A.GeoSpec

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.E

open Groups Matrix Effective

variable {K : IntermediateField ℚ ℂ} {n u m : Type}
  [DecidableEq n] [Fintype n] [Fintype u] [DecidableEq m] [Fintype m]

/-- Output is a subquotient, specified by two rational matrices.
Given exactly the two maps defining this flag, this is compatibility with
the operators in every étale slot, using the fixed scalar extensions to ℂ. -/
structure FinalFlag (X : Sys K n) (ρ : GK K →* GL m ZHat)
    (j : Matrix n u ℚ) (q : Matrix m u ℚ) : Prop where
  inj : Function.Injective j.mulVec
  surj : Function.Surjective q.mulVec
  compat (p : Nat.Primes) (γ : GK K) :
    let j' := j.map (algebraMap ℚ ℂ)
    let q' := q.map (algebraMap ℚ ℂ)
    ∃ D : Matrix u u ℂ,
      (X.rho p γ).val * j' = j' * D ∧
      (realize ρ p γ).val * q' = q' * D

/-- More general: output matrices are given as rational extractions. -/
def SysExtract (X : Sys K n) (ρ : GK K →* GL m ZHat)
    (A : Matrix m n ℚ) (B : Matrix n m ℚ) : Prop :=
  ∀ (p : Nat.Primes) (γ : GK K), (realize ρ p γ).val =
    A.map (algebraMap ℚ ℂ) * (X.rho p γ).val * B.map (algebraMap ℚ ℂ)

/-- Main algorithm statement, parameterized by seed format. Given an expression
as in §A (not requiring the extra dR matrices at subquotient steps), index data
and the two maps specifying the final flag and basis, the output meets
`EffectiveConclusion` for this system. In particular ρ itself is **not** an
algorithmic input; the algorithm must work uniformly for every compatible ρ,
indeed also for every possible evaluation (dR frame choices). -/
def Algorithm (seed : SysData) : Prop :=
  Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K]
    (i : EFI) (e : GeoExpr K i), nfData K ⟶ₑ e.input seed ⟶ₑ
    INPUT (u m : EFI) (j : Matrix i u ℚ) (q : Matrix m u ℚ),
    ALL (X : Sys K i) (_ : e.Fits X) (ρ : GK K →* GL m ZHat)
      (_ : FinalFlag X ρ j q),
        EffectiveConclusion ρ)

/-! ## Additional period-input interface -/

/-- Algorithmic task from a system: given rational extraction matrices
specifying an integral output, under the promise of compatibility supply
the effective conclusions for the output representation. -/
def ExtractAnswer : SysData :=
  fun K _ n _ _ _ X =>
    ALL (m : Type) [DecidableEq m] [Fintype m] [ERep m], finData m ⟶ₑ
    INPUT (A : Matrix m n ℚ) (B : Matrix n m ℚ),
    ALL (ρ : GK K →* GL m ZHat) (_ : SysExtract X ρ A B), EffectiveConclusion ρ

/-- Bridge from data on period matrices. -/
def EFromPeriod (geo : GeoPred) : Prop :=
  SysReduction (sysPeriodData geo) ExtractAnswer

end OAI.NumberTheory.Transcendence.MumfordTate.E
