module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.Format
public import OAI.NumberTheory.Transcendence.PeriodRelations.External.Polynomials
public import OAI.NumberTheory.Transcendence.MumfordTate.G.ConclusionDefs
public import OAI.NumberTheory.Transcendence.Groups.WeightedBasis

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Reconstruction

open External Marked Matrix Groups MumfordTate

/-! ## Output specification (mathematical) -/

variable {K : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n]

section

variable (Y : Sys K n)

/-- We describe closed subsets of GL by generators for the defining ideal.
Full vanishing ideal (over the specified field, and also after extension
to ℂ), in two matrices of variables for the matrix and its inverse.

Conventions match GLRelations in our earlier work.
Bound on count and degrees. -/
structure Defines {k : Type} [Field k] [Algebra k ℂ]
    (bound : ℕ) (s : Set (GL n ℂ)) (G : Finset (MvPolynomial (Bool × n × n) k)) : Prop where
  ideal : Ideal.span (G : Set _) = GLRelations k s
  extends_ideal :
    Ideal.span (MvPolynomial.map (algebraMap k ℂ) '' (G : Set _)) = GLRelations ℂ s
  vanishing (x : GL n ℂ) : x ∈ s ↔ ∀ p ∈ G, MvPolynomial.aeval (glEntries x) p = 0
  card : G.card ≤ bound
  degree (p) : p ∈ G → p.totalDegree ≤ bound

/-- The map to components. -/
def label (σ : GK K) : Set (GL n ℂ) :=
  Y.componentOf (Y.rho ⟨2, Nat.prime_two⟩ σ)

/-- Present the component-group identification by giving

* an absolute primitive generator χ for the component field,
* a row for each Galois automorphism over K, keyed by the image of χ,
  labelled by its component.

Labels exactly the connected components, bijective respecting multiplication.
Map works simultaneously for all ℓ.
-/
structure LabelTable (χ : qbar) (rows : Finset (qbar × Set (GL n ℂ))) : Prop
    extends AlgebraicNumbers.GalTable K (label Y) χ rows where
  field : primitive Y.componentField χ
  injective (σ τ : GK K) : label Y σ = label Y τ → σ.val χ = τ.val χ
  components : Set.range (label Y) = Y.componentOf '' SetLike.coe Y.group
  mul {σ τ} {g h : GL n ℂ} : g ∈ label Y σ → h ∈ label Y τ → g * h ∈ label Y (σ * τ)
  common (ℓ σ) : Y.rho ℓ σ ∈ label Y σ

/-- Hodge cocharacter, given by a weight vector w and an eigenbasis b.

We ask that it's in M and M(ℂ)-conjugate to the actual cocharacter
from the mixed Hodge structure, acting by z^p on Deligne's (p,q) pieces.
We also give a comparison q, with respect to which it's a splitting
of the Hodge filtration.

Algebraicity of b,q is imposed in the output encoding. -/
structure HodgeSplit (w : n → ℤ) (b q : GL n ℂ) : Prop where
  mt (z) : weightedBasisHom w b z ∈ Y.mt RI.hod
  conjugate : ∃ g ∈ Y.mt RI.hod,
    ∀ z, g * weightedBasisHom w b z * g⁻¹ = Y.T (.hod (z, 1))
  comparison : q ∈ zClosureOver qbar {Y.P}
  splits (a : ℤ) : Y.FdR RI.hod a =
    Submodule.span ℂ ((q * b).val.col '' {i | a ≤ w i})

/-! ## Linear outputs -/

/-- Rational basis of the Hodge vectors. -/
structure HodgeVectorBasis {d : ℕ} (v : Fin d → n → ℚ) : Prop where
  mhs : Y.IsMHS RI.hod
  independent : LinearIndependent ℚ v
  span (M) : Y.HasMHS RI.hod M →
    ∀ x, M.IsHodge x ↔ x ∈ Submodule.span ℚ (Set.range (fun i j => (v i j : ℂ)))

variable {m : Type} [DecidableEq m] [Fintype m] (Z : Sys K m)

/-- Rational basis of the Hodge morphisms. -/
structure HodgeHomBasis {d : ℕ} (f : Fin d → Matrix m n ℚ) : Prop where
  mhs : Y.IsMHS RI.hod ∧ Z.IsMHS RI.hod
  independent : LinearIndependent ℚ f
  span (M N) : Y.HasMHS RI.hod M → Z.HasMHS RI.hod N →
    ∀ x, M.IsHom N x ↔
      x ∈ Submodule.span ℚ (Set.range (fun i => (f i).map (algebraMap ℚ ℂ)))

/-- Rational basis of the morphisms respecting all realizations.
After extending scalars to ℚ_ℓ these give all Galois intertwiners. -/
structure ArithmeticHomBasis {d : ℕ} (f : Fin d → Matrix m n ℚ) : Prop where
  independent : LinearIndependent ℚ f
  span (x) : Y.IsHom Z x ↔
    x ∈ Submodule.span ℚ (Set.range (fun i => (f i).map (algebraMap ℚ ℂ)))
  intertwiners (ℓ : Nat.Primes) (x : Matrix m n ℚ_[ℓ]) :
    (∀ σ, x * (Y.rhoAdic ℓ σ).val = (Z.rhoAdic ℓ σ).val * x) ↔
      x ∈ Submodule.span ℚ_[ℓ] (Set.range (fun i => (f i).map (algebraMap ℚ ℚ_[ℓ])))

end

/-! ## Output encoding -/

namespace Output

variable {r s : ℕ}

def matrix {α : Type} (coeff : α → Token) (A : Matrix (Fin s) (Fin r) α) : Token :=
  array fun i => array fun j => coeff (A i j)

/-- Finite list, terms with unary exponents.
Variable tag: inverse-entry bit, row and column. -/
def equations {k : Type} [Field k] [Algebra k ℂ]
    (bound : ℕ) (coeff : k → Token) (S : Set (GL (Fin r) ℂ)) : Token :=
  GIVE G, requiring (Defines bound S G)
    (bag (sparse (fun index =>
      unary index.1.toNat ⊞ₜ unary index.2.1 ⊞ₜ unary index.2.2) coeff) G)

variable (Y : Sys K (Fin r)) (Z : Sys K (Fin s))

/-- Weights and two matrices, over one number field (also containing χ). -/
def splitting (χ : qbar) : Token :=
  GIVE w b q, requiring (HodgeSplit Y w b q) <|
    GIVE ψ, root ψ ⊞ₜ coord ψ χ ⊞ₜ
      array (fun i => integer (w i)) ⊞ₜ matrix (coord ψ) b.val ⊞ₜ matrix (coord ψ) q.val

/-- Rank, equations for M and Π, arithmetic torsor;
component field and labelled components;
geometric torsor (coefficients in the component field); Hodge cocharacter. -/
def reconstruction (θ : ℂ) (bound : ℕ) : Token :=
  unary r ⊞ₜ
  equations bound rational (SetLike.coe (Y.mt RI.hod)) ⊞ₜ
  equations bound rational (SetLike.coe Y.group) ⊞ₜ
  equations bound (fun x : K => coord θ x) (zClosureOver K {Y.P}) ⊞ₜ
  (GIVE χ rows, requiring (LabelTable Y χ rows) <|
    root χ ⊞ₜ coord χ θ ⊞ₜ
    bag (fun row => coord χ row.1 ⊞ₜ equations bound rational row.2) rows ⊞ₜ
    equations bound (fun x : qbar => coord χ x) (zClosureOver qbar {Y.P}) ⊞ₜ
    splitting Y χ)

/-- Also give the de Rham images of the returned vectors. -/
def vectors (θ : ℂ) : Token :=
  GIVE (d : ℕ) (v : Fin d → Fin r → ℚ), requiring (HodgeVectorBasis Y v) <|
    unary r ⊞ₜ unary d ⊞ₜ
    array (fun i => array fun j => rational (v i j)) ⊞ₜ
    (GIVE ψ, root ψ ⊞ₜ coord ψ θ ⊞ₜ
      array fun i => array fun j => coord ψ ((Y.P.val *ᵥ (fun k => (v i k : ℂ))) j))

def bettiMatrices {d : ℕ} (f : Fin d → Matrix (Fin s) (Fin r) ℚ) : Token :=
  array (fun i => matrix rational (f i))

def deRhamMatrices {d : ℕ} (ψ : ℂ) (f : Fin d → Matrix (Fin s) (Fin r) ℚ) : Token :=
  array (fun i => matrix (coord ψ) (Y.dR Z ((f i).map (algebraMap ℚ ℂ))))

def morphisms (θ : ℂ) : Token :=
  unary r ⊞ₜ unary s ⊞ₜ
  (GIVE (d : ℕ) (f : Fin d → Matrix (Fin s) (Fin r) ℚ), requiring (HodgeHomBasis Y Z f) <|
    unary d ⊞ₜ bettiMatrices f ⊞ₜ
    (GIVE ψ, root ψ ⊞ₜ coord ψ θ ⊞ₜ deRhamMatrices Y Z ψ f)) ⊞ₜ
  (GIVE (d : ℕ) (f : Fin d → Matrix (Fin s) (Fin r) ℚ), requiring (ArithmeticHomBasis Y Z f) <|
    unary d ⊞ₜ bettiMatrices f ⊞ₜ deRhamMatrices Y Z θ f)

end Output

/-! ## Main statements

The polynomial-time algorithms are in the sense of the External file.
Field given by dense irreducible polynomial and isolating box.
Parameters in power-basis coordinates.
-/

/-- Marked reconstruction, parts (i) and (ii). -/
def ReconstructionTheorem : Prop :=
  ∀ F : Format, ∃ (bound : ℕ) (f : Solver),
    ∀ (K : IntermediateField ℚ ℂ) [NumberField K]
      (θ : ℂ), primitive K θ →
    ∀ p : F.Input K,
      f.does (root θ ⊞ₜ p.token θ)
        (Output.reconstruction p.sys θ bound)

/-- Computing Hodge vectors and morphisms, realization morphisms and
Galois intertwiners.

Like the reconstruction theorem this works for arbitrary fixed formats,
thus in particular any fixed tensor constructions (including twists).
The two objects for morphisms may come from different formats and/or points.
-/
structure HodgeSolverTheorem : Prop where
  vectors (F : Format) : ∃ f : Solver,
    ∀ (K : IntermediateField ℚ ℂ) [NumberField K]
      (θ : ℂ), primitive K θ →
    ∀ p : F.Input K,
      f.does (root θ ⊞ₜ p.token θ)
        (Output.vectors p.sys θ)
  morphisms (F G : Format) : ∃ f : Solver,
    ∀ (K : IntermediateField ℚ ℂ) [NumberField K]
      (θ : ℂ), primitive K θ →
    ∀ (p : F.Input K) (q : G.Input K),
      f.does (root θ ⊞ₜ p.token θ ⊞ₜ q.token θ)
        (Output.morphisms p.sys q.sys θ)

end OAI.NumberTheory.Transcendence.PeriodRelations.Reconstruction
