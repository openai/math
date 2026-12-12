module

public import OAI.NumberTheory.Transcendence.Basic
public import OAI.NumberTheory.Transcendence.MumfordTate.M.Prepared
public import OAI.NumberTheory.Transcendence.Geo.Gauge.Sys
public import OAI.NumberTheory.Transcendence.MumfordTate.M.Shadow
import OAI.NumberTheory.Transcendence.MumfordTate.M.ShadowSub

/-!
# Premeasurement

Two versions of the condition on a prepared setup:
* `Weak`: stability and pairing at the anchor for gauges over ℚ;
* `Full`: additionally at algebraic fibers for gauges over qbar,
  including constancy of shadow operators.

`PreExistence` is the assertion we use as input for measured-space
existence. This is a statement purely about Betti cohomology and
universal operations on it.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

open AlgebraicGeometry Matrix Groups Betti Curves

local notation "s₀" => algebraMap ℚ ℂ
local notation "s'" => algebraMap qbar ℂ

lemma Stage.basedQbar (S : Stage) : s' (algebraMap ℚ qbar S.a) = (S.base.anchor : ℂ) := by
  rw [← IsScalarTower.algebraMap_apply, S.based]

namespace Setup

variable (S : Setup)

abbrev universal : GSys s₀ S.indices :=
  (S.atPt S.a).gsys s₀ S.r S.b

/-- Universal system for the measured space. -/
def univ : GSys s₀ S.T :=
  shadowSys S.universal

lemma univ_P : S.univ.P = 1 := shadow_one

lemma univ_T (g : Gauge s₀) :
    S.univ.T g = shadow (S.universal.T g) := rfl

/-- Stability and pairing under gauges at the anchor. -/
def Stable : Prop :=
  ∀ g : Gauge s₀, IsGood (S.universal.T g).val S.P.bC.val S.P.bC.val
    (g.chi ^ S.r) (tblock (S.universal.T g).val)

namespace Stable

variable {S} (h : S.Stable)
include h

lemma casts : Casts S.universal := ⟨.gl_one, fun g => (h g).flag⟩

lemma good (g : Gauge s₀) :
    IsGood (S.universal.T g).val S.P.bC.val S.P.bC.val
      (g.chi ^ S.r) (glDual (S.univ.T g)).val := by
  rw [univ_T, (h g).flag.dual_shadow]
  exact h g

lemma tblock_eq (g : Gauge s₀) :
    tblock (S.universal.T g).val = (glDual (S.univ.T g)).val :=
  (h.good g).t_eq

lemma shadow_eq (g : Gauge s₀) :
    S.univ.T g = glDual (h g).flag.tgl :=
  (h g).flag.shadow_eq

lemma isNori_univ : IsNori s₀ S.univ :=
  h.casts.closed (tensorClosed_isNori _) (Cell.isNori_gsys ..)

end Stable

variable [StiffGeometry]

/-- Universal system on a transported basis. -/
abbrev there {k : Type} [Field k] [Algebra ℚ k] {z : S.base.plane}
    (s : k →+* ℂ) (x : k) (hx : s x = (z : ℂ)) (γ : πpath S.base.anchor z) :
    GSys s S.indices :=
  (S.atPt x).gsys s S.r (S.atBasis s x hx γ)

abbrev again : GSys s' S.indices :=
  S.there s' _ S.basedQbar (.refl _)

/-- Additional condition over qbar. -/
def Uniform : Prop :=
  ∀ {z : S.base.plane} (x : qbar) (hx : s' x = (z : ℂ)) (γ : πpath S.base.anchor z)
    (g : Gauge s'),
    IsGood ((S.there s' x hx γ).T g).val S.P.bC.val S.P.bC.val
      (g.chi ^ S.r) (tblock (S.again.T g).val)

/-- Weak premeasurement. -/
structure Weak (p : Nat.Primes) : Prop extends S.Prepared where
  fortified : S.Fortified p
  stable : S.Stable

/-- Full premeasurement. -/
structure Full (p : Nat.Primes) : Prop extends S.Weak p where
  uniform : S.Uniform

end Setup

open Filter

/-- All sufficiently high twists occur in full premeasurements. -/
def PreExistence : Prop :=
  ∀ [Betti.StiffGeometry] (p : Nat.Primes) {n : Type} [DecidableEq n] [Fintype n]
    (Y : GSys s₀ n), IsNori s₀ Y →
    ∀ᶠ d : ℕ in atTop,
      ∃ S : Setup, S.Full p ∧ (Y.tateTwist (GSys.tate s₀) d).Subquotient S.univ

end OAI.NumberTheory.Transcendence.MumfordTate.M
