module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Realizes
public import OAI.NumberTheory.Transcendence.Groups.RSys.Period
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Tate
public import OAI.NumberTheory.Transcendence.Groups.Group.Basic
public import OAI.NumberTheory.Transcendence.Exponential.MClass

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.EI

open Matrix Groups AlgebraicGeometry

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

/-- Center condition on a realization in frames. -/
def Centered (X : HSys n) : Prop :=
  zdim (SetLike.coe (zIdentityComponent (subgroupCenter ((X.sum hTate).mt id)))) = 1

/-- Tate-centered abelian variety: dimension-one connected center of the Mumford–Tate
group, including Tate. Uses the period realization for frames
(see also frame-independence statement). -/
def TateCentered (A : AGp (Sp qbar)) : Prop :=
  ∃ (n : FI) (X : HSys n), A.Realizes X ∧ Centered X

def FlatGenerator : RSys.Pred qbar HT :=
  fun _ _ _ X => ∃ M : OneMotive qbar, TateCentered M.semi.A ∧ M.Realizes X

/-- Period field of 1-motives with Tate-centered abelian part. -/
def F1Flat : IntermediateField qbar ℂ :=
  FlatGenerator.periodField

/-- Framed finite list of abelian homologies, viewed as a single direct-sum system.
Using the sum coordinates (not needing to switch to arbitrary bases of the sum).
Allows repetitions, arbitrary bracketings, empty sums. -/
inductive AbList : RSys.Pred qbar HT where
  | nil : AbList (RSys.trivialSys _ _ Empty)
  | single {n : Type} [DecidableEq n] [Fintype n] {A : AGp (Sp qbar)}
      {X : HSys n} (h : A.Realizes X) : AbList X
  | sum {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
      {X : HSys n} {Y : HSys m} : AbList X → AbList Y → AbList (X.sum Y)

/-- Field of periods of abelian homologies and Tate. -/
def abField : IntermediateField qbar ℂ :=
  let p : RSys.Pred qbar HT := fun _ _ _ X => ∃ A : AGp (Sp qbar), A.Realizes X
  p.periodField ⊔ matrixField qbar hTate.P

/-- Comparison torsor's comparison point in coordinates,
choosing any trivialization over the algebraic numbers. -/
def IsPeriodPoint (X : HSys n) (p : X.group) : Prop :=
  IsRationalPoint qbar (X.P * p.val⁻¹)

/-- A character value on a finite system. -/
def CharacterValue (X : HSys n) (z : ℂ) : Prop :=
  ∃ p : X.group, IsPeriodPoint X p ∧
    ∃ χ : X.group →* ℂˣ, Regular χ ∧ RationalOn qbar χ ∧ ↑(χ p) = z

/-- Character period (here using the pure systems). -/
def IsCharacterPeriod (z : ℂ) : Prop :=
  ∃ (n : FI) (X : HSys n), AbList X ∧ CharacterValue (X.sum hTate) z

/-- Space 𝒳 of character periods in complex multiplicative classes. -/
def characterSpace : Submodule ℚ MClass :=
  Submodule.span ℚ (mclass '' {z | IsCharacterPeriod z})

/-- Space 𝒯. -/
def tateLine : Submodule ℚ MClass :=
  ℚ ∙ mclass Real.pi

/-! ## Central invariants -/

/-- Elements acting trivially on the last block. -/
def leftBlock (n : Type) [DecidableEq n] [Fintype n] :
    Subgroup (GL (n ⊕ Unit) ℂ) :=
  (glSum.comp (MonoidHom.inl _ _)).range

/-- Connected kernel C_L from the paper (include Tate in the system). -/
def centralKernel (X : HSys n) : Subgroup (GL (n ⊕ Unit) ℂ) :=
  zIdentityComponent <|
    zIdentityComponent (subgroupCenter (X.sum hTate).group) ⊓ leftBlock n

def coordEval (a : MvPolynomial (n × n) qbar) (x : GL n ℂ) : ℂ :=
  MvPolynomial.aeval (fun ij => x ij.1 ij.2) a

/-- Invariant rational function value. We represent the rational function by
a quotient and test invariance on the torsor by cross-multiplication. -/
def InvariantValue (X : HSys n) (H : Subgroup (GL n ℂ)) (z : ℂ) : Prop :=
  ∃ a b : MvPolynomial (n × n) qbar,
    coordEval b X.P ≠ 0 ∧ z = coordEval a X.P / coordEval b X.P ∧
    ∀ x ∈ X.torsor, ∀ g ∈ H,
      coordEval a x * coordEval b (x * g) = coordEval b x * coordEval a (x * g)

/-- Pure invariant values; the paper's `B₀` is the compositum of 𝒫^♭ and this. -/
def invariantField : IntermediateField qbar ℂ :=
  IntermediateField.adjoin qbar {z | ∃ (n : FI) (X : HSys n), AbList X ∧
    InvariantValue (X.sum hTate) (centralKernel X) z}

end OAI.NumberTheory.Transcendence.Exponential.EI
