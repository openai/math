module

public import OAI.NumberTheory.Transcendence.PeriodSystems.FramedSystems
public import OAI.NumberTheory.Transcendence.Curves.Paths.EtalePathMap
public import OAI.NumberTheory.Transcendence.PeriodSystems.TateCharacter
public import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix
public import OAI.NumberTheory.Transcendence.Groups.RSys.TateDefs
public import Mathlib.Topology.Instances.Matrix

/-!
# Adelic transport with a rational lattice

A transport matrix is assigned to each étale path in each p-adic
realization of a marked base. Its rational lattice gives integral models of the
matrices and the level-four condition at all lifted points.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodSystems

open _root_.AlgebraicGeometry CategoryTheory Curves.Paths
open Matrix Groups

def MarkedBase.complexPoints (W : MarkedBase) : C(W.Cover, W.model.X.pt ℂ) :=
  ⟨fun t => (W.coveringPoint t).val, continuous_subtype_val.comp W.covering.continuous⟩

abbrev MarkedEtalePath (W : MarkedBase) (t u : W.Cover) :=
  ComplexEtalePath (W.complexPoints t) (W.complexPoints u)

@[ext] structure AdelicTransport (W : MarkedBase) (n : Type) [DecidableEq n] [Fintype n] where
  transport (p : Nat.Primes) (t u : W.Cover) (w : MarkedEtalePath W t u) : GL n ℚ_[p]
  latticeBasis : GL n ℚ

namespace AdelicTransport

variable {V W : MarkedBase} {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]

abbrev two : Nat.Primes := ⟨2, Nat.prime_two⟩

variable (r : AdelicTransport W n)

/-- Matrix in lattice coordinates. Columns of `latticeBasis` are the lattice basis. -/
def latticeMatrix (p : Nat.Primes) (t u : W.Cover) (w : MarkedEtalePath W t u) : GL n ℚ_[p] :=
  let b := GeneralLinearGroup.map (algebraMap ℚ ℚ_[p]) r.latticeBasis
  b⁻¹ * r.transport p t u w * b

def IntegralModel (p : Nat.Primes) (g : GL m ℤ_[p]) (h : GL m ℚ_[p]) : Prop :=
  GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) g = h

def IsTrivialModFour (g : GL m ℤ_[2]) : Prop :=
  GeneralLinearGroup.map (PadicInt.toZModPow 2) g = 1

def IsIntegral : Prop :=
  ∀ p t u w, ∃ g, IntegralModel p g (r.latticeMatrix p t u w)

/-- HasLevelFour four, on the given lattice, using every point as basepoint. -/
def HasLevelFour : Prop :=
  ∀ t w, ∃ g, IntegralModel two g (r.latticeMatrix two t t w) ∧ IsTrivialModFour g

/-- Local system in the markers (also need compatibility for changing
between markings at a point, not imposed here). -/
structure IsLocalSystem : Prop where
  cont (p : Nat.Primes) (t u : W.Cover) : Continuous (r.transport p t u)
  trans (p : Nat.Primes) {t u v : W.Cover} (w : MarkedEtalePath W t u) (w' : MarkedEtalePath W u v) :
      r.transport p t v (w.trans w') = r.transport p u v w' * r.transport p t u w
  arch [EtaleAnFacts] (p : Nat.Primes) {t u : W.Cover} (γ : Curves.πpath t u) :
      r.transport p t u (Arch.path W.complexPoints γ) = 1

structure IsIntegralLocalSystem : Prop extends IsLocalSystem r where
  integral : r.IsIntegral

def identityEmbedding {X : Scheme.{0}} {x y : X.pt ℂ} (e : x = y) :
    EtEmbedding (Arch.toGeomPt x) (Arch.toGeomPt y) where
  hom := .id ℂ
  comm := by subst y; simp

/-- Switching markings at a point uses this path (just the constant path). -/
def changeLiftPath {t u : W.Cover} (e : W.coveringPoint t = W.coveringPoint u) : MarkedEtalePath W t u :=
  (identityEmbedding (congrArg Subtype.val e)).path

/-- IsIntegralLocalSystem and compatibility for changes of marking.
Compatibility at each pair of lifts of the same complex point. -/
structure AgreesWithBetti (M : MarkedBettiData W n) : Prop extends IsIntegralLocalSystem r where
  follows {t u} (e : W.coveringPoint t = W.coveringPoint u) :
    ∃ g : GL n ℚ, GeneralLinearGroup.map (algebraMap ℚ ℂ) g = M.shift t u e ∧
      ∀ p : Nat.Primes, GeneralLinearGroup.map (algebraMap ℚ ℚ_[p]) g =
        r.transport p t u (changeLiftPath e)

def dual : AdelicTransport W n where
  transport p t u w := glDual (r.transport p t u w)
  latticeBasis := glDual r.latticeBasis

def sum (s : AdelicTransport W m) : AdelicTransport W (n ⊕ m) where
  transport p t u w := glSum (r.transport p t u w, s.transport p t u w)
  latticeBasis := glSum (r.latticeBasis, s.latticeBasis)

def tens (s : AdelicTransport W m) : AdelicTransport W (n × m) where
  transport p t u w := glTens (r.transport p t u w, s.transport p t u w)
  latticeBasis := glTens (r.latticeBasis, s.latticeBasis)

def reindex (e : n ≃ m) : AdelicTransport W m where
  transport p t u w := glReindex e (r.transport p t u w)
  latticeBasis := glReindex e r.latticeBasis

def pull (j : MarkedBaseMap V W) : AdelicTransport V n where
  transport p t u w := r.transport p (j.lift t) (j.lift u)
    (mapEtalePath j.f (j.coveringPoint t).symm (j.coveringPoint u).symm w)
  latticeBasis := r.latticeBasis

def relattice (b : GL n ℚ) : AdelicTransport W n :=
  { r with latticeBasis := b }

def trivial : AdelicTransport W n where
  transport _ _ _ _ := 1
  latticeBasis := 1

variable (W)

def toSpecRat : W.model.X ⟶ Sp ℚ :=
  W.model.π ≫ Sp.map (algebraMap ℚ W.field)

def tate : AdelicTransport W Unit where
  transport p _ _ w := GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p])
    (gl1.symm (TateCharacter.pullback p (toSpecRat W) w))
  latticeBasis := 1

end AdelicTransport

end OAI.NumberTheory.Transcendence.PeriodSystems
