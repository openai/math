module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.Semistable
public import OAI.NumberTheory.Transcendence.MumfordTate.J.Spec

/-!
# Lifting the adelic representation (Paper 1, thm:J-lift)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift

open J Deep Groups Matrix Arith.Local

variable {n : Type} [DecidableEq n] [Fintype n]

/-- An algebraic representation of G over ℚp: a morphism to GL
on the functor of points, in matrix coordinates. What `funAt` does
off G is immaterial. -/
structure AlgRep (G : Model n) (p : Nat.Primes) (m : Type) [DecidableEq m] [Fintype m] where
  funAt (R : Type) [CommRing R] [Algebra ℚ_[p] R] : GL n R → GL m R
  mul {R : Type} [CommRing R] [Algebra ℚ_[p] R] {x y : GL n R} :
    x ∈ G.pts R → y ∈ G.pts R → funAt R (x * y) = funAt R x * funAt R y
  natural {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ_[p] R] [Algebra ℚ_[p] S]
    (f : R →ₐ[ℚ_[p]] S) {x} :
    x ∈ G.pts R → GeneralLinearGroup.map f.toRingHom (funAt R x) =
      funAt S (GeneralLinearGroup.map f.toRingHom x)

/-- B-trivial on all algebraic representations. -/
def PeriodProperty {p : Nat.Primes} (G : Model n) (B : Subalgebra ℚ_[p] (BD p))
    {H : Subgroup (GQp p)} (ρ : H → GL n ℚ_[p]) : Prop :=
  ∀ (m : Type) [DecidableEq m] [Fintype m] (f : AlgRep G p m),
    BTrivial B (f.funAt ℚ_[p] ∘ ρ)

variable {K : IntermediateField ℚ ℂ}

/-- Family of local representations with common source. -/
abbrev Family (K : IntermediateField ℚ ℂ) (n : Type) [DecidableEq n] [Fintype n] :=
  (p : Nat.Primes) → GK K →* GL n ℚ_[p]

structure LocalProperties (G : Model n) (ρ : Family K n) : Prop where
  semistable (p : Nat.Primes) (ι : qbar →+* Qpbar p) :
    PeriodProperty (p := p) G (BS p) (fun g => ρ p (resK K ι g))
  crystalline : ∃ b : ℕ, ∀ p : Nat.Primes, b < p.val → ∀ ι : qbar →+* Qpbar p,
    PeriodProperty (p := p) G (BC p) (fun g => ρ p (resK K ι g))
  unipotent (p ℓ : Nat.Primes) (hne : p ≠ ℓ) (ι : qbar →+* Qpbar ℓ)
    (g : GK K) (hg : g ∈ inertiaAt K ι) : IsNilpotent ((ρ p g).val - 1)
  unramified : ∃ b : ℕ, ∀ p ℓ : Nat.Primes, p ≠ ℓ → b < ℓ.val → ∀ ι : qbar →+* Qpbar ℓ,
    ∀ g ∈ inertiaAt K ι, ρ p g = 1

structure FullProduct (G : Model n) (ρ : Family K n) : Prop where
  compact (p) : IsCompact (Set.range (ρ p))
  isOpen (p : Nat.Primes) : IsOpen {x : G.pts ℚ_[p] | x.val ∈ Set.range (ρ p)}
  full : ∃ b : ℕ, ∀ p : Nat.Primes, b < p.val →
    Set.range (ρ p) = rationalize p '' G.pts ℤ_[p]
  product (x : (p : Nat.Primes) → GL n ℚ_[p]) :
    (∀ p, x p ∈ Set.range (ρ p)) → ∃ g, ∀ p, ρ p g = x p

def afCoord (p : Nat.Primes) : GL n AF →* GL n ℚ_[p] :=
  GeneralLinearGroup.map (RestrictedProduct.evalRingHom _ p)

def coords (r : GK K →* GL n AF) : Family K n :=
  fun p => (afCoord p).comp r

def HasLift {G : Model n} (c : Cover G)
    (φ : (p : Nat.Primes) → GK K → GL n ℚ_[p]) : Prop :=
  ∃ r : GK K →* GL (Fin c.m) AF, Continuous r ∧
    (∀ g, r g ∈ c.H.pts AF) ∧
    (∀ p g, c.q (coords r p g) = φ p g) ∧
    LocalProperties c.H (coords r) ∧ FullProduct c.H (coords r)

/-- Lifting the adelic representation (thm:J-lift). Use exactly
the maximal Hodge cover of an adelic image report as in thm:J. -/
def Result (geo : GeoPred) : Prop :=
  ∀ {K : IntermediateField ℚ ℂ} [NumberField K]
    {n : Type} [DecidableEq n] [Fintype n] (X : Sys K n),
    geo K X → Stable X →
    ∃ r : Report n, CorrectFor X r ∧
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (h : X.componentField ≤ L),
      HasLift r.cover (fun p g => (X.base (X.le_componentField.trans h)).rhoAdic p g)

end OAI.NumberTheory.Transcendence.MumfordTate.JLift
