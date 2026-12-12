module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.CodecExpression
public import OAI.NumberTheory.Transcendence.Groups.Group.Relations
public import OAI.NumberTheory.Transcendence.Groups.WeightedBasis
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Defs

/-!
# External geometric algorithm: statement for a realization package
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.Codec

open Matrix MumfordTate Groups

variable (pp : Deep.PP)

namespace Format

variable {K : IntermediateField ℚ ℂ} {i : Idx}

/-- Equations in GL including inverse coordinates (variables:
entries of matrix then entries of inverse). -/
def equations {R : Type} [Field R] [Algebra R ℂ] (cf : R → Format)
    (s : Set (GL i ℂ)) : Format :=
  provide fun ps : List (MvPolynomial (Bool × i × i) R) =>
    require (Ideal.span {p | p ∈ ps} = GLRelations R s ∧
      ∀ g, g ∈ s ↔ ∀ p ∈ ps, MvPolynomial.aeval (glEntries g) p = 0)
      (.list (.poly (.prod .bool (i.label.prod i.label)) cf) ps)

/-- Groups over ℚ; then period torsors over K and qbar. -/
def groups (X : Sys K i) : Format :=
  .equations .rat (SetLike.coe X.group) ∧ₙ .equations .rat (SetLike.coe (X.mt RI.hod)) ∧ₙ
  .equations (R := K) .coeff X.torsor ∧ₙ
  .equations (R := qbar) .coeff {q | X.P⁻¹ * q ∈ X.mt RI.hod}

/-- Cocharacter conjugate within M to the Hodge cocharacter. -/
def cocharacter (X : Sys K i) : Format :=
  provide fun wb : (i → ℤ) × GL i qbar =>
    require (∃ g ∈ X.mt RI.hod, ∀ t, X.T (.hod (t, 1)) =
      g * weightedBasisHom wb.1
        (GeneralLinearGroup.map (algebraMap qbar ℂ) wb.2) t * g⁻¹)
      (.vec i.label .int wb.1 ∧ₙ .matrix i.label i.label .coeff wb.2.val)

def spanning {R : Type} [Field R] [Algebra R ℂ] (cf : R → Format)
    (s : Submodule ℂ (i → ℂ)) : Format :=
  provide fun l : List (i → R) =>
    require (s = Submodule.span ℂ ((fun v => (algebraMap R ℂ) ∘ v) '' {v | v ∈ l}))
      (.list (.vec i.label cf) l)

/-- Test Hodge stability and Galois stability;
when stable give spanning vectors for the de Rham subspace.
The second bit tests stability even for each single prime. -/
def tests (X : Sys K i) (s : Submodule ℂ (i → ℂ)) (M : MHS i) (ℓ : Nat.Primes) : Format :=
  conditional (M.IsSub s) (.spanning (R := qbar) .coeff (X.dRSub s)) ∧ₙ
  conditional (∀ g, MatStable (X.rho ℓ g).val s) (.spanning (R := K) .coeff (X.dRSub s))

end Format

def Problem.completion (x : Problem) : Format :=
  conditional (x.expr.Valid pp) (provide fun X =>
    require (x.expr.Fits pp X) (x.expr.frames pp X))

/-- Expression with subquotient frame data. -/
structure Framed extends Problem where
  sys : Sys K i

def Framed.input (x : Framed) : Format :=
  x.toProblem.input ∧ₙ require (x.expr.Fits pp x.sys) (x.expr.frames pp x.sys)

/-- Hodge structures and ℓ are for the specification only: not given
to the algorithm (so e.g. tests stability for all primes with one bit).
See thm:G for actual Hodge structures. -/
structure Query extends Framed where
  M : MHS i
  actual : sys.HasMHS RI.hod M
  subspace : Submodule ℂ (i → ℂ)
  prime : Nat.Primes

/-- Code determines value. -/
def Unambiguous {α : Type*} (f : α → Format) : Prop :=
  ∀ a b n, (f a).accepts n → (f b).accepts n → a = b

/-- At given Cell display data and degree, a bases code determines the bases.
(Not a priori obvious, e.g. a de Rham code uses an auxiliary Cell.) -/
def BasesUnique (K : Type) [Field K] [Algebra K ℂ] (cf : K → Format) : Prop :=
  ∀ (A : Object K) (i : Idx), Unambiguous (fun r : A.Frames i =>
    Format.bases cf A.label i.label r)

/-- External corroboration of the geometric algorithm, using partial recursive
functions ℕ → ℕ in Mathlib. -/
structure ExternalA : Prop where
  geometry : Geometry
  label (ι : Type) [Finite ι] : Nonempty (Label ι)
  input (x : Problem) : x.input.Admits
  frames (x : Problem) (X : Sys x.K x.i) :
    (x.expr.frames pp X).Admits ↔ x.expr.Fits pp X
  bases_unique_rat : BasesUnique ℚ .rat
  bases_unique (K : IntermediateField ℚ ℂ) [NumberField K] : BasesUnique K .coeff
  frames_unique (x : Problem) : Unambiguous (x.expr.frames pp)
  coverage (K : IntermediateField ℚ ℂ) [NumberField K] (i : Idx) (X : Sys K i) :
    (∃ e : Expr K i, e.Fits pp X) ↔ Geometric pp K X
  complete : Algorithm Problem.input (Problem.completion pp)
  compute : Algorithm (Framed.input pp) fun x => .groups x.sys ∧ₙ .cocharacter x.sys
  spanning (i : Idx) (l : List (i → ℚ)) :
    (Format.spanning .rat (i := i)
      (Submodule.span ℂ ((fun v => (algebraMap ℚ ℂ) ∘ v) '' {v | v ∈ l}))).Admits
  test : Algorithm
    (fun q : Query => q.toFramed.input pp ∧ₙ .spanning .rat q.subspace)
    (fun q => .tests q.sys q.subspace q.M q.prime)

end OAI.NumberTheory.Transcendence.Effective.Codec
