module

public import OAI.NumberTheory.Transcendence.MumfordTate.E.OrbitDefs
public import OAI.NumberTheory.Transcendence.Groups.Group.Defs
public import OAI.NumberTheory.Transcendence.Groups.Group.Relations
public import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# The common group and integral orbit: definitions

Conclusions for paper 1, Theorem E, formulated at the level of a single adelic
representation. Coordinates here are always taken in the basis of the given
lattice. For applications to geometric systems the abstract source group
is specialized to the Galois group of a number field.

We work with concrete linear algebraic groups per the conventions of
`OAI.NumberTheory.Transcendence.Groups`: complex points of a closed subgroup of GL,
with field of definition understood as invariance under automorphisms.
`GLRelations` supplies the ideal of equations; for a subgroup defined over ℚ
these equations over ℚ recover the full ideal over ℂ by base change.
We specify the ℓ-adic Zariski closure using all polynomial equations, in
both matrix and inverse entries; for the residual assertion we likewise
give a scheme-theoretic conclusion (membership in the ideal).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.E

open Groups Matrix MvPolynomial

variable {Γ n : Type} [Group Γ] [DecidableEq n] [Fintype n]
variable (ρ : Γ →* GL n ZHat)

/-! ## The common group -/

/-- Canonical candidate: algebraic subgroup generated over ℚ by the images,
using the fixed embeddings of the p-adics in ℂ. -/
def piGroup : Subgroup (GL n ℂ) :=
  zSubgroupClosureOver ℚ (⋃ p : Nat.Primes, Set.range (realize ρ p))

/-- Representation at p over the p-adic field. -/
def localRep (p : Nat.Primes) : Γ →* GL n ℚ_[p.val] :=
  (GeneralLinearGroup.map (PadicInt.Coe.ringHom.comp (ZHat.proj p))).comp ρ

structure IsMonodromy (G : Subgroup (GL n ℂ)) : Prop where
  closed : ZClosed (G : Set (GL n ℂ))
  rational : DefinedOver ℚ (G : Set (GL n ℂ))
  padic (p : Nat.Primes) (f : MvPolynomial (Bool × n × n) ℚ_[p.val]) :
    f ∈ (GLRelations ℚ (G : Set (GL n ℂ))).map (MvPolynomial.map (algebraMap ℚ ℚ_[p.val])) ↔
      ∀ γ, eval (glEntries (localRep ρ p γ)) f = 0

theorem piGroup_closed :
    ZClosed (piGroup ρ : Set (GL n ℂ)) :=
  zClosed_zSubgroupClosureOver ..

theorem piGroup_rational :
    DefinedOver ℚ (piGroup ρ : Set (GL n ℂ)) :=
  definedOver_zSubgroupClosureOver ℚ _

theorem realize_mem_piGroup (p : Nat.Primes) (γ : Γ) :
    realize ρ p γ ∈ piGroup ρ :=
  subset_zSubgroupClosureOver ℚ _ (Set.mem_iUnion.mpr ⟨p, γ, rfl⟩)

/-! ## The integral orbit -/

/-- Stability of a rational subspace after scalar extension. -/
def PiStable (W : Submodule ℚ (n → ℚ)) : Prop :=
  let WC := Submodule.span ℂ ((fun v => algebraMap ℚ ℂ ∘ v) '' (W : Set (n → ℚ)))
  ∀ g ∈ piGroup ρ, ∀ x ∈ WC, g.val *ᵥ x ∈ WC

/-- The minimal subspace W_e. -/
def MinimalSpace (e : n → ℤ) (W : Submodule ℚ (n → ℚ)) : Prop :=
  IsLeast {V | Int.cast ∘ e ∈ V ∧ PiStable ρ V} W

/-! ## Equations -/

/-- Span after base change of a list of polynomials. -/
def spanEquations (R : Type) [CommRing R] {σ : Type} (l : List (MvPolynomial σ ℤ)) :
    Submodule R (MvPolynomial σ R) :=
  Submodule.span R (MvPolynomial.map (Int.castRingHom R) '' {f | f ∈ l})

/-- Representation at p over a characteristic p field. -/
def residualRep (p : Nat.Primes) (k : Type) [Field k] [CharP k p.val] : Γ →* GL n k :=
  (GeneralLinearGroup.map
    (((ZMod.castHom (show p.val ∣ p.val from dvd_refl _) k).comp PadicInt.toZMod).comp (ZHat.proj p))).comp ρ

/-- Residual equations property at p to a given degree. Every low-degree equation
on the residual image belongs to the base changed ideal of the schematic closure.
The latter ideal before base change is `GLRelations ℤ`, by contraction.
All fields here can be taken in the small universe (including the usual
`AlgebraicClosure` of the residue field). -/
def ResidualEquations (b : ℕ) (p : Nat.Primes) : Prop :=
  ∀ (k : Type) [Field k] [CharP k p.val] (f : MvPolynomial (Bool × n × n) k),
    f.totalDegree ≤ b → (∀ γ, eval (glEntries (residualRep ρ p k γ)) f = 0) →
    f ∈ (GLRelations ℤ (piGroup ρ : Set (GL n ℂ))).map (MvPolynomial.map (Int.castRingHom k))

/-- Correctness of degree ≤ b equation data: d specifies exceptional primes (prime factors),
and l is a spanning list, even integrally. The computed spaces include
the variant using only forward matrix entries: the same description by linear
span and imposing zero coefficients for monomials using inverse-entry variables. -/
structure EquationsCert (b d : ℕ) (l : List (MvPolynomial (Bool × n × n) ℤ)) : Prop where
  d_pos : 0 < d
  span {R : Type} [CommRing R] [Algebra R ℂ] (hi : Function.Injective (algebraMap R ℂ))
      (f : MvPolynomial (Bool × n × n) R) :
    f ∈ spanEquations R l ↔
      f.totalDegree ≤ b ∧ f ∈ GLRelations R (piGroup ρ : Set (GL n ℂ))
  residual (p : Nat.Primes) (hp : ¬ p.val ∣ d) :
    ResidualEquations ρ b p
  residual_span (p : Nat.Primes) (hp : ¬ p.val ∣ d)
      {k : Type} [Field k] [CharP k p.val] (f : MvPolynomial (Bool × n × n) k) :
    f ∈ spanEquations k l ↔
      f.totalDegree ≤ b ∧ ∀ γ, eval (glEntries (residualRep ρ p k γ)) f = 0

/-! ## Statement package -/

/-- Qualitative conclusions of Theorem E. See also `EffectiveConclusion`
for the algorithmic task. -/
structure Conclusion : Prop where
  common : IsMonodromy ρ (piGroup ρ)
  unique (G : Subgroup (GL n ℂ)) : IsMonodromy ρ G → G = piGroup ρ
  orbit : OrbitIso ρ
  minimal {e W d} : OrbitCert ρ e W d → MinimalSpace ρ e (W.over ℚ)
  equations (b : ℕ) : ∃ d l, EquationsCert ρ b d l

end OAI.NumberTheory.Transcendence.MumfordTate.E
