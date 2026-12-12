module

public import OAI.NumberTheory.Transcendence.Arith.Local.Defs
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Basic
public import OAI.NumberTheory.Transcendence.Groups.RSys.WeightDefs
public import OAI.NumberTheory.Transcendence.Groups.RSys.Hom

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Matrix Groups MumfordTate

namespace Groups.RSys

variable {K : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n]

/-- Semisimplicity: each subobject splits off (specifically, a projector onto
the subobject). -/
def SplitsAll {I : Type*} (X : RSys K I n) : Prop :=
  ∀ U : Submodule ℂ (n → ℂ), X.IsSub U →
    ∃ f : Matrix n n ℂ, X.IsHom X f ∧ (∀ x, f *ᵥ x ∈ U) ∧ ∀ x ∈ U, f *ᵥ x = x

/-- Standard lattice stable at every prime. -/
def ZFrame (X : Sys K n) : Prop :=
  ∀ (p : Nat.Primes) (σ : GK K) (i j), ‖(X.rhoAdic p σ).val i j‖ ≤ 1

end Groups.RSys

namespace MumfordTate.H

open Arith.Local

/-- Exceptional set at the finite places. One can specify, e.g., the pointed
places over any finite set of finite places of K. -/
structure Ramification (K : IntermediateField ℚ ℂ) where
  bad (p : Nat.Primes) (ι : qbar →+* Qpbar p) : Prop
  bounded : ∀ᶠ p in Filter.cofinite, ∀ ι, ¬ bad p ι

abbrev Pred (K : IntermediateField ℚ ℂ) := RSys.Pred K (RI K)

variable {K : IntermediateField ℚ ℂ}
variable (P : Pred K) (ℓ : Nat.Primes) (S : Ramification K)

/-- Union of the inertia subgroups for the good pointed places. -/
def Ramification.inertia : Set (GK K) :=
  {σ | ∃ p ι, ¬ S.bad p ι ∧
    ∃ g : localGal K ι, g.val ∈ Arith.Local.inertia p.val ∧ resK K ι g = σ}

/-- Objects unramified outside S (on their ℓ-actions). -/
def T : Pred K :=
  fun _ _ _ X => P X ∧ ∀ σ ∈ S.inertia, X.rho ℓ σ = 1

/-- Objects with stable lattice. -/
def WithZ : Pred K :=
  fun _ _ _ X => P X ∧ X.ZFrame

abbrev TI : Pred K := WithZ (T P ℓ S)

/-! ## Finiteness -/

section

variable (K) in
/-- Finite choices per pointed place and Frobenius element. -/
abbrev Traces :=
  (p : Nat.Primes) → (qbar →+* Qpbar p) → GK K → Finset ℚ_[ℓ]

variable (Θ : Traces K ℓ)

/-- Systems subject to trace constraints (only at good places). -/
def Bounded : Pred K :=
  fun _ _ _ X => T P ℓ S X ∧ ∀ p ι, ¬ S.bad p ι →
    ∀ σ, IsGeoFrobK K ι σ → (X.rhoAdic ℓ σ).val.trace ∈ Θ p ι σ

/-- One object of T contains each of the bounded systems of rank ≤ N. -/
def Universal (N : ℕ) : Prop :=
  ∃ (m : FI) (Y : Sys K m), T P ℓ S Y ∧
    ∀ {n : Type} [DecidableEq n] [Fintype n], Fintype.card n ≤ N →
      ∀ X : Sys K n, Bounded P ℓ S Θ X →
        ∃ f, X.IsHom Y f ∧ Function.Injective f.mulVec

def CommonPeriodSpace (N : ℕ) : Prop :=
  ∃ V : Submodule K ℂ, FiniteDimensional K V ∧
    ∀ {n : Type} [DecidableEq n] [Fintype n], Fintype.card n ≤ N →
      ∀ X : Sys K n, Bounded P ℓ S Θ X →
        ∀ i j, X.P.val i j ∈ V ∧ (X.P⁻¹).val i j ∈ V

/-- Finitely many representatives. -/
def FiniteUpTo {α : Type*} (r : α → α → Prop) (s : Set α) : Prop :=
  ∃ t : Finset α, (∀ y ∈ t, y ∈ s) ∧ ∀ x ∈ s, ∃ y ∈ t, r x y

variable {n : Type} [DecidableEq n] [Fintype n]

def IntegralIso (X Y : Sys K n) : Prop :=
  ∃ M : GL n ℤ, X.IsHom Y (M.val.map (algebraMap ℤ ℂ))

def IntegralPolarized (X : Sys K n) (target : ℤ → Sys K Unit) (B : Matrix n n ℤ) : Prop :=
  ∃ w, X.PureWeight RI.hod w ∧
    X.IsPolarization (.hod weilParam) (target w) (B.map (algebraMap ℤ ℂ))

def PolarizedIso (x y : Sys K n × Matrix n n ℤ) : Prop :=
  ∃ M : GL n ℤ, x.1.IsHom y.1 (M.val.map (algebraMap ℤ ℂ)) ∧
    M.valᵀ * y.2 * M.val = x.2

variable (n)

/-- Finiteness up to isomorphism in dimension `card n`
(we may use the same indexing n for all objects of this dimension). -/
structure FiniteRank : Prop where
  rational : FiniteUpTo RSys.Isomorphic {X : Sys K n | P X ∧ X.SplitsAll}
  integral : FiniteUpTo IntegralIso {X : Sys K n | WithZ P X ∧ X.SplitsAll}
  polarized (target : ℤ → Sys K Unit) (D : ℕ) :
    FiniteUpTo PolarizedIso {x : Sys K n × Matrix n n ℤ |
      WithZ P x.1 ∧ IntegralPolarized x.1 target x.2 ∧ x.2.det.natAbs ≤ D}

end

/-- P1 thm:H, for the class of systems P. -/
structure Finiteness : Prop where
  finite (ℓ : Nat.Primes) (S : Ramification K) (Θ) (n : Type) [DecidableEq n] [Fintype n] :
    FiniteRank (Bounded P ℓ S Θ) n
  universal (ℓ : Nat.Primes) (S : Ramification K) (Θ) (N) : Universal P ℓ S Θ N
  periods (ℓ : Nat.Primes) (S : Ramification K) (Θ) (N) : CommonPeriodSpace P ℓ S Θ N

/-! ## Integral extensions -/

section

variable {a b : Type} [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
variable (A : Sys K a) (B : Sys K b)

/-- Extension of A by B with middle term in P (where P typically encodes
membership in T, and optionally a stable lattice).

By splitting on Betti spaces (lattices), we use Betti coordinates in which
the injection and projection are the standard ones; this models every
extension. -/
structure Extension where
  X : Sys K (b ⊕ a)
  mem : P X
  left : B.IsHom X (fromRows 1 0)
  right : X.IsHom A (fromCols 0 1)

variable {A B P}

def Extension.forget (x : Extension (WithZ P) A B) : Extension P A B :=
  ⟨x.X, x.mem.1, x.left, x.right⟩

/-- Baer diagram for forming x plus r times y. In our coordinates, F must
have the two maps to x,y identifying it with the pullback over the diagonal
of A. Then z must be obtained via pushout by (1,r) on B⊕B, i.e., quotient
of F killing (-r,1). For integral extensions here r must be integral. -/
def IsBaer (x y z : Extension P A B) (r : ℂ) : Prop :=
  ∃ (F : Sys K ((b ⊕ b) ⊕ a)), P F ∧
    F.IsHom x.X (fromBlocks (fromCols 1 0) 0 0 1) ∧
    F.IsHom y.X (fromBlocks (fromCols 0 1) 0 0 1) ∧
    F.IsHom z.X (fromBlocks (fromCols 1 (r • 1)) 0 0 1)

/-- Identifying a class map with Baer Ext. Use:
* R=ℤ, P=TI, for integral extensions;
* R=ℚ, P=T, for ordinary extensions in T. -/
structure IsExt (R : Type) [CommRing R] [Algebra R ℂ]
    {M : Type} [AddCommGroup M] [Module R M]
    (cls : Extension P A B → M) : Prop where
  surjective : Function.Surjective cls
  /-- Isomorphism respecting ends: shear by a Betti matrix over R. -/
  eq_iff (x y) : cls x = cls y ↔
    ∃ f : Matrix b a R, x.X.IsHom y.X (fromBlocks 1 (f.map (algebraMap R ℂ)) 0 1)
  baerExists (x y : Extension P A B) (r : R) : ∃ z, IsBaer x y z (algebraMap R ℂ r)
  baer (x y z) (r : R) : IsBaer x y z (algebraMap R ℂ r) → cls z = cls x + r • cls y

/-- Canonical extension cocycle in Galois realization. -/
def Extension.cocycle (x : Extension P A B) (ℓ : Nat.Primes) (σ : GK K) :
    Matrix b a ℚ_[ℓ] :=
  (x.X.rhoAdic ℓ σ).val.toBlocks₁₂ * ((A.rhoAdic ℓ σ)⁻¹).val

variable (A B)

/-- Action on Hom(A,B). Integral Hom has matrices over ℤℓ. -/
def etAct (ℓ : Nat.Primes) (σ : GK K) (f : Matrix b a ℚ_[ℓ]) : Matrix b a ℚ_[ℓ] :=
  (B.rhoAdic ℓ σ).val * f * ((A.rhoAdic ℓ σ)⁻¹).val

variable (P)

open TensorProduct

/-- P1 thm:H-integral conclusions for given P,ℓ,S,A,B as data.
Here the extension groups are also constructed. -/
structure IntegralData where
  /-- Integral Baer group with class map and properties -/
  E : Type
  [groupE : AddCommGroup E]
  cls : Extension (TI P ℓ S) A B → E
  isExt : IsExt ℤ cls
  /-- Rational Ext¹ in T with class map and properties -/
  V : Type
  [groupV : AddCommGroup V]
  [moduleV : Module ℚ V]
  clsQ : Extension (T P ℓ S) A B → V
  isExtQ : IsExt ℚ clsQ
  /-- Finite generation -/
  finite : Module.Finite ℤ E
  /-- Forgetting induces isomorphism after tensor ℚ -/
  rational : ∃ e : ℚ ⊗[ℤ] E ≃ₗ[ℚ] V,
    ∀ x, e (1 ⊗ₜ cls x) = clsQ x.forget
  /-- Realizations give continuous integral 1-cocycles, unramified for p=ℓ -/
  realization (p : Nat.Primes) (x : Extension (TI P ℓ S) A B) :
    Continuous (x.cocycle p) ∧ (∀ σ i j, ‖x.cocycle p σ i j‖ ≤ 1) ∧
    (∀ σ τ, x.cocycle p (σ * τ) = x.cocycle p σ + etAct A B p σ (x.cocycle p τ)) ∧
    (p = ℓ → ∀ σ ∈ S.inertia, x.cocycle p σ = 0)
  /-- Exact injection criterion on cocycles: the map from
  ℤp ⊗ E given by realization into continuous H¹ (unramified outside S for p=ℓ)
  is well-defined and injective. We express it directly for formal linear
  combinations, which generate on the domain. -/
  criterion (p : Nat.Primes) {ι : Type} [Fintype ι] (x : ι → Extension (TI P ℓ S) A B)
    (c : ι → ℤ_[p]) :
    (∑ i, c i ⊗ₜ[ℤ] cls (x i)) = 0 ↔
      ∃ f : Matrix b a ℚ_[p], (∀ k j, ‖f k j‖ ≤ 1) ∧
        ∀ σ, (∑ i, (c i : ℚ_[p]) • (x i).cocycle p σ) = etAct A B p σ f - f

attribute [instance] IntegralData.groupE IntegralData.groupV IntegralData.moduleV

end

/-- P1 thm:H-integral, for P. -/
def IntegralExtensions : Prop :=
  ∀ (ℓ : Nat.Primes) (S : Ramification K)
    {a b : Type} [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    (A : Sys K a) (B : Sys K b), TI P ℓ S A → TI P ℓ S B →
      Nonempty (IntegralData P ℓ S A B)

/-- The two results together, on geometric systems specified by geo.
Also include tensor-closed sub-predicates, so we can restrict e.g.
to systems generated by actual pairs. -/
structure SystemsResults (geo : GeoPred) : Prop where
  closed (K : IntermediateField ℚ ℂ) [NumberField K] : (geo K).TensorClosed
  etale {K : IntermediateField ℚ ℂ} [NumberField K] {n : Type} [DecidableEq n] [Fintype n]
    (X : Sys K n) (hx : geo K X) : X.Etale
  results {K : IntermediateField ℚ ℂ} [NumberField K]
    (P : Pred K) (hp : RSys.Pred.TensorClosed P) (hle : P ≤ geo K) :
    Finiteness P ∧ IntegralExtensions P

lemma SystemsResults.finiteness {geo : GeoPred} (h : SystemsResults geo)
    (K : IntermediateField ℚ ℂ) [NumberField K] : Finiteness (geo K) :=
  (h.results _ (h.closed K) le_rfl).1

lemma SystemsResults.integral {geo : GeoPred} (h : SystemsResults geo)
    (K : IntermediateField ℚ ℂ) [NumberField K] : IntegralExtensions (geo K) :=
  (h.results _ (h.closed K) le_rfl).2

end MumfordTate.H
end OAI.NumberTheory.Transcendence
