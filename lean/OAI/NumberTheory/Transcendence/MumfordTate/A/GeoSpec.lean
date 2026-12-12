module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Basic
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Defs
public import OAI.NumberTheory.Transcendence.Groups.Group.Relations
public import OAI.NumberTheory.Transcendence.Groups.WeightedBasis
public import OAI.NumberTheory.Transcendence.Eff.NumberFieldDefs
public import OAI.NumberTheory.Transcendence.Eff.MatrixDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.EffDefs

@[expose] public noncomputable section

open Matrix

namespace OAI.NumberTheory.Transcendence.Effective

open Groups MumfordTate

/-- A format for data on a realization system.
By convention `nfData K` and `finData n` may be given separately. -/
abbrev SysData :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K]
    ⦃n : Type⦄ [DecidableEq n] [Fintype n] [ERep n], Sys K n → ETask

/-- Compute one kind of data from another, uniformly for all number fields,
dimensions, and systems. -/
def SysReduction (fromData toData : SysData) : Prop :=
  Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K]
    (n : Type) [DecidableEq n] [Fintype n] [ERep n] (X : Sys K n),
    nfData K ⟶ₑ finData n ⟶ₑ fromData K X ⟶ₑ toData K X)

/-- Finite index set with representation. -/
structure EFI extends FI where
  [rep : ERep α]

attribute [instance] EFI.rep

instance : CoeSort EFI Type where
  coe i := i.α

abbrev EFI.of (α : Type) [DecidableEq α] [Fintype α] [ERep α] : EFI :=
  { α }

instance : ERep EFI :=
  ⟨fun i => finData i⟩

/-- Geometric expressions: constructor tags, dimensions,
systems at leaves, Betti matrices. -/
inductive GeoExpr (K : IntermediateField ℚ ℂ) : EFI → Type 1 where
  | leaf {i : EFI} (X : Sys K i) : GeoExpr K i
  | unit : GeoExpr K (.of Unit)
  | sum {i j : EFI} (e : GeoExpr K i) (f : GeoExpr K j) : GeoExpr K (.of (i ⊕ j))
  | tens {i j : EFI} (e : GeoExpr K i) (f : GeoExpr K j) : GeoExpr K (.of (i × j))
  | dual {i} (e : GeoExpr K i) : GeoExpr K i
  | sub {i j : EFI} (e : GeoExpr K i) (b : Matrix i j ℚ) : GeoExpr K j
  | quot {i j : EFI} (e : GeoExpr K i) (b : Matrix j i ℚ) : GeoExpr K j

namespace GeoExpr

variable {K : IntermediateField ℚ ℂ} {i : EFI}

def tag : ∀ {i}, GeoExpr K i → ℕ
  | _, .leaf _ => 0
  | _, .unit => 1
  | _, .sum .. => 2
  | _, .tens .. => 3
  | _, .dual .. => 4
  | _, .sub .. => 5
  | _, .quot .. => 6

/-- Input: at each node give its basis index data, constructor tag,
then payload (generator data, child or children, rational matrix). -/
def input (seed : SysData) [NumberField K] {i} (e : GeoExpr K i) : ETask :=
  getE i ∧ₑ getE e.tag ∧ₑ
    match i, e with
    | _, .leaf X => seed K X
    | _, .unit => idleE
    | _, .sum f g => input seed f ∧ₑ input seed g
    | _, .tens f g => input seed f ∧ₑ input seed g
    | _, .dual f => input seed f
    | _, .sub f b => input seed f ∧ₑ getE b
    | _, .quot f b => input seed f ∧ₑ getE b

section

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  (X : Sys K n) (Y : Sys K m) (b : Matrix m n ℚ)

def Mono : Prop :=
  X.IsHom Y (b.map (algebraMap ℚ ℂ)) ∧ Function.Injective (b.map (algebraMap ℚ ℂ)).mulVec

def Epi : Prop :=
  X.IsHom Y (b.map (algebraMap ℚ ℂ)) ∧ Function.Surjective (b.map (algebraMap ℚ ℂ)).mulVec

def dRMat [ERep m] [ERep n] : ETask :=
  FIND d : Matrix m n K, d.map (algebraMap K ℂ) = X.dR Y (b.map (algebraMap ℚ ℂ))

end

/-- Is X one of the possible evaluations of an expression?
That is, can all its subexpressions be realized, obtaining X?
de Rham frames at subquotient nodes are arbitrary. -/
def Fits : ∀ {i}, GeoExpr K i → Sys K i → Prop
  | _, .leaf Y, X => X = Y
  | _, .unit, X => X = RSys.unit _ _
  | _, .sum e f, X => ∃ Y Z, e.Fits Y ∧ f.Fits Z ∧ X = Y.sum Z
  | _, .tens e f, X => ∃ Y Z, e.Fits Y ∧ f.Fits Z ∧ X = Y.tens Z
  | _, .dual e, X => ∃ Y, e.Fits Y ∧ X = Y.dual
  | _, .sub e b, X => ∃ Y, e.Fits Y ∧ Mono X Y b
  | _, .quot e b, X => ∃ Y, e.Fits Y ∧ Epi Y X b

def Valid (e : GeoExpr K i) : Prop :=
  ∃ X, e.Fits X

/-- Data for an evaluation of an expression as X.
Give a de Rham matrix over K at each subquotient node. -/
def frames : ∀ {i}, GeoExpr K i → Sys K i → ETask
  | _, .leaf Y, X => ensureE (X = Y) idleE
  | _, .unit, X => ensureE (X = RSys.unit _ _) idleE
  | _, .sum e f, X =>
    SOME Y Z, ensureE (e.Fits Y ∧ f.Fits Z ∧ X = Y.sum Z)
      (e.frames Y ∧ₑ f.frames Z)
  | _, .tens e f, X =>
    SOME Y Z, ensureE (e.Fits Y ∧ f.Fits Z ∧ X = Y.tens Z)
      (e.frames Y ∧ₑ f.frames Z)
  | _, .dual e, X =>
    SOME Y, ensureE (e.Fits Y ∧ X = Y.dual) (e.frames Y)
  | _, .sub e b, X =>
    SOME Y, ensureE (e.Fits Y ∧ Mono X Y b) (e.frames Y ∧ₑ dRMat X Y b)
  | _, .quot e b, X =>
    SOME Y, ensureE (e.Fits Y ∧ Epi Y X b) (e.frames Y ∧ₑ dRMat Y X b)

/-- Task of giving a possible system and its frame data. -/
def complete (e : GeoExpr K i) : ETask :=
  SOME X, ensureE (e.Fits X) (e.frames X)

end GeoExpr

/-- Data on a system by presenting it through a geometric expression,
using a particular format for the generators. Includes de Rham data. -/
def made (seed : SysData) : SysData :=
  fun K _ n _ _ _ X => SOME e : GeoExpr K (.of n),
    e.input seed ∧ₑ ensureE (e.Fits X) (e.frames X)

section

variable {n : Type} [DecidableEq n] [Fintype n] [ERep n]
  {K : IntermediateField ℚ ℂ}

/-- Compute generators for the ideal (using both matrix and inverse coordinates).
The zero locus must recover the given set exactly. -/
def glEquations (R : Type) [Field R] [Algebra R ℂ] [ERep R]
    (s : Set (GL n ℂ)) : ETask :=
  FIND ps : List (MvPolynomial (Bool × n × n) R),
    Ideal.span {p | p ∈ ps} = GLRelations R s ∧
    ∀ g, g ∈ s ↔ ∀ p ∈ ps, MvPolynomial.aeval (glEntries g) p = 0

/-- Compute generators for a vector subspace, over a given field. -/
def linSpace (R : Type) [Field R] [Algebra R ℂ] [ERep R]
    (s : Submodule ℂ (n → ℂ)) : ETask :=
  FIND l : List (n → R),
    s = Submodule.span ℂ ((fun v => (algebraMap R ℂ) ∘ v) '' {v | v ∈ l})

variable (X : Sys K n)

/-- Equations for the groups Π, M and their period torsors. -/
def torsorAnswers : ETask :=
  glEquations ℚ (SetLike.coe X.group) ∧ₑ glEquations ℚ (SetLike.coe (X.mt RI.hod)) ∧ₑ
  glEquations K X.torsor ∧ₑ glEquations qbar {q | X.P⁻¹ * q ∈ X.mt RI.hod}

/-- Hodge and Galois stability tests and corresponding de Rham subspaces.
The Galois test is asked even for each single prime, returning the same bit. -/
def subspaceAnswers : ETask :=
  ALL s, linSpace ℚ s ⟶ₑ (
    (ALL (M : MHS n) (_ : X.HasMHS RI.hod M),
      getE (M.IsSub s) ∧ₑ (ALL _ : M.IsSub s, linSpace qbar (X.dRSub s))) ∧ₑ
    (ALL ℓ,
      getE (∀ g, MatStable (X.rho ℓ g).val s) ∧ₑ
      (ALL _ : ∀ g, MatStable (X.rho ℓ g).val s, linSpace K (X.dRSub s))) ∧ₑ
    getE (∀ ℓ g, MatStable (X.rho ℓ g).val s) ∧ₑ
    getE (X.IsSub s)
    )

/-- A cocharacter over qbar, conjugate within the Mumford–Tate group to
the (first) Hodge cocharacter. -/
def muAnswer : ETask :=
  FIND wb : (n → ℤ) × GL n qbar,
    ∃ g ∈ X.mt RI.hod, ∀ t,
      X.T (.hod (t, 1)) =
        g * weightedBasisHom wb.1
          (GeneralLinearGroup.map (algebraMap qbar ℂ) wb.2) t * g⁻¹

/-- Compute the de Rham Hodge filtration. -/
def filAnswer : ETask :=
  INPUT i, linSpace K (X.FdR RI.hod i)

end

def geoAnswers : SysData :=
  fun _ _ _ _ _ _ X =>
    torsorAnswers X ∧ₑ subspaceAnswers X ∧ₑ muAnswer X ∧ₑ filAnswer X

/-- Coverage of data on systems. For finite index types in arbitrary
representations we condition on supply of `finData`, i.e., listing
their elements and deciding equality. Recall anyone is free to represent
a finite set simply by numbers. -/
def SysCoverage (geo : GeoPred) (D : SysData) : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K]
    (n : Type) [DecidableEq n] [Fintype n] [ERep n] (X : Sys K n),
    Can (finData n) → (Can (D K X) ↔ geo K X)

/-- Algorithm on geometric expressions, with coverage and specification lemmas. -/
structure GeoAlgorithm (geo : GeoPred) (seed : SysData) : Prop where
  /-- Decide validity of an input expression and, if valid, compute de Rham data. -/
  completion : Can (
    ALL (K : IntermediateField ℚ ℂ) [NumberField K] (i : EFI) (e : GeoExpr K i),
      nfData K ⟶ₑ e.input seed ⟶ₑ
        getE e.Valid ∧ₑ (ALL _ : e.Valid, e.complete))
  /-- Given an input expression together with de Rham data, answer the questions. -/
  answers : SysReduction (made seed) geoAnswers
  coverage : SysCoverage geo (made seed)
  /-- In completing an expression only the de Rham basis is free.
  For any two evaluations, identity is an isomorphism. -/
  unique {K : IntermediateField ℚ ℂ}
    {i : EFI} (e : GeoExpr K i) {X Y : Sys K i}
    (hX : e.Fits X) (hY : e.Fits Y) :
    X.IsHom Y 1
  /-- The frame-data format admits every evaluation. -/
  frames {K : IntermediateField ℚ ℂ} [NumberField K] {i : EFI}
    (e : GeoExpr K i) (X : Sys K i) (h : Can (e.input seed)) :
    Can (e.frames X) ↔ e.Fits X

/-! ## Period input and capture -/

/-- An alternative input: under the promise of being geometric, give
the period matrix, entry-by-entry as ratios of periods. -/
def sysPeriodData (geo : GeoPred) : SysData :=
  fun K _ _ _ _ _ X => ensureE (geo K X) (INPUT i j, kzFrac (X.P.val i j))

/-- Answer the questions even using this smaller input.
Includes uniform conversion *to* this input. -/
structure GeoByPeriod (geo : GeoPred) (seed : SysData) : Prop where
  of_made : SysReduction (made seed) (sysPeriodData geo)
  answers : SysReduction (sysPeriodData geo) geoAnswers

/-- Give z as a ratio of polynomials over qbar evaluated at P. -/
def glExpression {n : Type} [DecidableEq n] [Fintype n] [ERep n]
    (P : GL n ℂ) (z : ℂ) : ETask :=
  FIND r : MvPolynomial (Bool × n × n) qbar × MvPolynomial (Bool × n × n) qbar,
    MvPolynomial.aeval (glEntries P) r.2 ≠ 0 ∧
    z = MvPolynomial.aeval (glEntries P) r.1 / MvPolynomial.aeval (glEntries P) r.2

/-- Put KZ inputs on a common geometric system. -/
def GeoCapture (geo : GeoPred) : Prop :=
  Can (ALL (ι : Type) [Fintype ι] [ERep ι] (x : ι → ℂ),
    finData ι ⟶ₑ (INPUT i, kzFrac (x i)) ⟶ₑ
    SOME (n : EFI) (X : Sys ⊥ n), getE n ∧ₑ sysPeriodData geo ⊥ X ∧ₑ
      INPUT i, glExpression X.P (x i))

end OAI.NumberTheory.Transcendence.Effective
