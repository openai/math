module

public import OAI.NumberTheory.Transcendence.MixedTate.TateField
public import OAI.NumberTheory.Transcendence.MixedTate.OverOne
public import OAI.NumberTheory.Transcendence.MixedTate.Joint.Overlap
public import OAI.NumberTheory.Transcendence.MixedTate.Joint.Spec
public import OAI.NumberTheory.Transcendence.Arith.Diophantine.Bounds

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate

open Groups RSys.Pred Arith Matrix Hoffman

abbrev jointField := F1 ⊔ FT

/-- `prop:overlap`. -/
def PeriodOverlap : Prop := OverlapResult IsOneMotivic IsMixedTate

/-- Joint equivariance on Kummer extensions implies joint motivic compatibility. -/
def JointCore : Prop :=
  ∀ {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    {A : HSys n} {T : HSys m}, IsOneMotivic A → IsMixedTate T →
    hTate.GeneratedBy A → hTate.GeneratedBy T → JointOnKummer A T

/-- Kummer compatibility and classification. -/
def PeriodKummer : Prop := KummerResult IsOneMotivic IsMixedTate

section

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

def jointTuple (x : GL n ℂ × GL m ℂ) : n × n ⊕ m × m → ℂ :=
  Sum.elim (fun i => x.1 i.1 i.2) (fun j => x.2 j.1 j.2)

/-- Quantitative lower bound `eq:main-measure`; height in base two as there.
Uniform, independent of choice of generator J of common quotient. -/
def JointMeasure (A : HSys n) (T : HSys m) : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, 2 ≤ C ∧
    ∀ f : MvPolynomial (n × n ⊕ m × m) qbar, f.totalDegree ≤ d →
    ∀ {b : Type} [DecidableEq b] [Fintype b] {J : HSys b},
      KummerPart (commonLogs A T) J →
      (∃ x ∈ jointTorsor A T J, MvPolynomial.aeval (jointTuple x) f ≠ 0) →
      (2:ℝ) ^ (-((2:ℝ) ^ (C *
        Real.logb 2 (2 + (jointDegree f.coeff : ℝ) + affineHeight f.coeff / Real.log 2) ^ C))) ≤
        ‖MvPolynomial.aeval (jointTuple (A.P,T.P)) f‖

end

/-- `thm:joint` qualitative and `prop:finite-overlap`. -/
def FiniteOverlap : Prop :=
  ∀ {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    {A : HSys n} {T : HSys m}, IsOneMotivic A → IsMixedTate T →
    hTate.GeneratedBy A → hTate.GeneratedBy T → JointResult A T

/-- `thm:joint`, including quantitative, also without the assumption that
all Kummer motives of T are in A. -/
def JointPeriodTheorem : Prop :=
  ∀ {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    {A : HSys n} {T : HSys m}, IsOneMotivic A → IsMixedTate T →
    hTate.GeneratedBy A → hTate.GeneratedBy T → JointResult A T ∧ JointMeasure A T

/-- `cor:algebraic`. -/
structure AlgebraicBounds : Prop where
  fixed (s : Type) [Finite s] (z : s → ℂ) :
    (∀ i, IsAlgebraic jointField (z i)) → HasQuasiMeasure z
  univariate (z : ℂ) : IsAlgebraic jointField z → HasQuasiUnivariateMeasure z

def PeriodMZV : Prop := ∀ s, Admissible s → (mzv s : ℂ) ∈ RT

def PeriodDirichlet : Prop := ∀ i : DLIndex, i.val ∈ RT

def JointCurve : Prop := jointField ≤ Curves.periodField

end OAI.NumberTheory.Transcendence.MixedTate
