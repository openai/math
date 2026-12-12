module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Basic
public import OAI.NumberTheory.Transcendence.Arith.Local.Defs
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.CForms

open Groups MixedTate.Modular.Weight Matrix Arith.Local Filter
open scoped ComplexConjugate

/-- A normalized holomorphic cuspidal newform, with weight `n+2` bundled. -/
@[ext] structure Form where
  n : ℕ
  form : Newform n

abbrev Form.w (f : Form) := f.n + 1
abbrev Form.level (f : Form) := f.form.level
abbrev Form.eps (f : Form) : DirichletCharacter ℂ f.level := f.form.eps
abbrev Form.a (f : Form) : ℕ → ℂ := f.form.a

/-! ### Periods -/

/-- Comparison on a rank-two plane with algebraic Betti and de Rham bases,
with the indicated Frobenius traces, in geometric realization systems.

We allow either indexing convention:
* `bar = false`: the geometric Frobenius trace is a_p.
* `bar = true`: the trace is its complex conjugate.

Here `b` is the Betti basis of the plane, `d` is the corresponding de Rham
basis (corresponding *via* `P`, i.e. our Betti→de Rham convention).
Injectivity for `b` automatically gives it for `d`. The `ρ` records
étale action in the basis `b`. -/
def IndexedPeriod (geo : GeoPred) (bar : Bool) (f : Form) (P : GL (Fin 2) ℂ) : Prop :=
  ∃ (ι : FI) (X : Sys ⊥ ι) (b d : Matrix ι (Fin 2) ℂ)
    (ℓ : Nat.Primes) (ρ : GK ⊥ → GL (Fin 2) ℂ),
    geo ⊥ X ∧
    IsRationalPoint qbar b ∧ IsRationalPoint qbar d ∧
    Function.Injective b.mulVec ∧
    X.P.val * b = d * P.val ∧
    (∀ σ, (X.rho ℓ σ).val * b = b * (ρ σ).val) ∧
    (∀ᶠ p : Nat.Primes in cofinite,
      ∀ (i : qbar →+* PadicAlgCl p) (σ : GK ⊥), IsGeoFrobK ⊥ i σ →
        (ρ σ).val.trace = if bar then conj (f.a p) else f.a p)

/-- Either indexing convention. -/
def HasPeriod (geo : GeoPred) (f : Form) (P : GL (Fin 2) ℂ) : Prop :=
  ∃ bar, IndexedPeriod geo bar f P

/-! ### Counting -/

/-- Twist by Dirichlet character, tested on prime coefficients (agreement
away from a finite set). We prove that this also forces weight equality
and the corresponding nebentype twist away from finitely many primes. -/
def TwistBy (f g : Form) {N : ℕ} (χ : DirichletCharacter ℂ N) : Prop :=
  ∀ᶠ p : Nat.Primes in cofinite, g.a p = χ p.val * f.a p

def Twist (f g : Form) : Prop :=
  ∃ (N : ℕ) (_ : NeZero N) (χ : DirichletCharacter ℂ N), TwistBy f g χ

/-- Field cut out by the Dirichlet character, via cyclotomic action. -/
def CutsOut {N : ℕ} (χ : DirichletCharacter ℂ N) (K : IntermediateField ℚ qbar) : Prop :=
  ∀ (σ : Gal(qbar/ℚ)) (a : (ZMod N)ˣ),
    (∀ z : qbar, z ^ N = 1 → σ z = z ^ (a : ZMod N).val) →
    (χ a = 1 ↔ σ ∈ K.fixingSubgroup)

/-- Imaginary quadratic. -/
def Imaginary (K : IntermediateField ℚ qbar) : Prop :=
  Module.finrank ℚ K = 2 ∧ ∃ z : qbar, z ∈ K ∧ conj (z : ℂ) ≠ (z : ℂ)

/-- CM form, by the indicated field (nontrivial Dirichlet self-twist;
quadratic and imaginary will follow automatically). -/
def CMBy (f : Form) (K : IntermediateField ℚ qbar) : Prop :=
  ∃ (N : ℕ) (_ : NeZero N) (χ : DirichletCharacter ℂ N),
    χ ≠ 1 ∧ TwistBy f f χ ∧ CutsOut χ K

def CM (f : Form) : Prop := ∃ K, CMBy f K

variable {ι : Type}

/-- The twist classes of the non-CM forms among a family. -/
def classes (F : ι → Form) : Set (Set Form) :=
  {C | ∃ i, ¬CM (F i) ∧ C = {g | Twist (F i) g}}

/-- The imaginary quadratic fields of the CM forms among a family. -/
def fields (F : ι → Form) : Set (IntermediateField ℚ qbar) :=
  {K | ∃ i, CMBy (F i) K}

/-! ### Polynomial relations -/

/-- Indices for adjoining a scalar (`none`) and the entries of the matrices. -/
abbrev Vars (ι : Type) := Option (ι × Fin 2 × Fin 2)

abbrev tpi : ℂ := 2 * Real.pi * Complex.I

/-- Numbers under consideration. -/
def tuple (P : ι → GL (Fin 2) ℂ) : Vars ι → ℂ
  | none => tpi
  | some (i, j, k) => (P i).val j k

/-- OAI.NumberTheory.Transcendence degree of `qbar(2πi,P)` over qbar. -/
abbrev degree (P : ι → GL (Fin 2) ℂ) : Cardinal :=
  Algebra.trdeg qbar (IntermediateField.adjoin qbar (Set.range (tuple P)))

open MvPolynomial

/-- Determinant equation with a normalizing constant. -/
def detRelation (F : ι → Form) (c : ι → qbarˣ) (i : ι) : MvPolynomial (Vars ι) qbar :=
  X none ^ (F i).w * (Matrix.of fun j k => X (some (i, j, k))).det - C (c i : qbar)

/-- The determinant equations generate the ideal of relations. -/
def OnlyDet (F : ι → Form) (P : ι → GL (Fin 2) ℂ) : Prop :=
  ∃ c : ι → qbarˣ, ∀ Q : MvPolynomial (Vars ι) qbar,
    aeval (tuple P) Q = 0 ↔ Q ∈ Ideal.span (Set.range (detRelation F c))

/-! ### Statements -/

/-- Full period theorem, including assertions clarifying twist and CM conventions. -/
structure Claims (geo : GeoPred) : Prop where
  exists_period (f : Form) (bar : Bool) : ∃ P, IndexedPeriod geo bar f P
  determinant (f : Form) (P : GL (Fin 2) ℂ) :
    HasPeriod geo f P → tpi ^ f.w * P.val.det ∈ qbar
  trdeg {ι : Type} [Finite ι] (F : ι → Form) (P : ι → GL (Fin 2) ℂ) :
    (∀ i, HasPeriod geo (F i) (P i)) →
    degree P = 1 + 3 * Nat.card (classes F) + Nat.card (fields F)
  level_one {ι : Type} [Finite ι] (F : ι → Form) (P : ι → GL (Fin 2) ℂ) :
    Function.Injective F → (∀ i, (F i).level = 1) →
    (∀ i, HasPeriod geo (F i) (P i)) →
    degree P = 3 * Nat.card ι + 1 ∧ OnlyDet F P
  counting {ι : Type} [Finite ι] (F : ι → Form) :
    (classes F).Finite ∧ (fields F).Finite
  twist : Equivalence Twist
  twist_invariant (f g : Form) : Twist f g → CMBy f = CMBy g
  twist_compatible (f g : Form) {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    TwistBy f g χ → f.n = g.n ∧
      ∀ᶠ p : Nat.Primes in cofinite, g.eps p.val = χ p.val ^ 2 * f.eps p.val
  self_twist (f : Form) {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    TwistBy f f χ → χ ≠ 1 → χ ^ 2 = 1 ∧ ∃ K, CutsOut χ K ∧ CMBy f K
  imaginary (f : Form) (K : IntermediateField ℚ qbar) : CMBy f K → Imaginary K
  cm_unique (f : Form) : CM f → ∃! K, CMBy f K
  level_one_noncm (f : Form) : f.level = 1 → ¬ CM f
  level_one_twist (f g : Form) : f.level = 1 → g.level = 1 → Twist f g → f = g

end OAI.NumberTheory.Transcendence.MumfordTate.CForms
