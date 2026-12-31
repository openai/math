module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Gate
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Voice.Regulated

/-!
# Exact pressure venues
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac NNReal Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Ranked Filter Topology
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {V : Voice D} {g : Gallery D}
variable {m d : Machine D.P} {E : N}
variable {T : Rule m E} {X : M.Sq m.A.pos} {z : M.Rect m.A.pos Unit}
variable {k total : ℝ}
variable {L Q : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice Q] [Ranked Q] [CutOK Q]

variable (V)

/-- Calibrated pressure for carrier T. -/
structure Accord (X : M.Sq m.A.pos) (z) (T : Rule m E) (k total : ℝ) : Prop where
  sat (t : ℝ) {a b : ℝ≥0} : k + max t 0 ≤ a → k + max t 0 ≤ b →
    V.price X z t [(a,T)] = V.price X z t [(b,T)]
  tail : ∀ᶠ t in atTop, ∀ a : ℝ≥0, k + max t 0 ≤ a →
    V.price X z t [(a,T)] = total + t * D.mass T X

def Inside (T U : Rule m E) := D.Formula U ∧ U ≤ T

/-- Evaluating subtemplates in a horizontal degree, with all capacities exact. -/
structure Venue (X : M.Sq m.A.pos) (z) (T : Rule m E) (k total : ℝ)
    (φ : Degree L) (see : Rule m E → L) (r : ℝ) : Prop where
  pos : 0 < r
  bot : see ⊥ = ⊥
  top : see T = ⊤

  mono {U W} : U ≤ W → W ≤ T → see U ≤ see W
  rank {U} : Inside T U → rk (see U) = D.mass U X * r
  semistable (u) : φ u ≤ 0
  whole : φ.total = total*r
  price (t : ℝ) {a : ℝ≥0} (ha : k + max t 0 ≤ a) {J : CutTilt (Rule m E)} :
    J.Uses (Inside T) →
    V.price X z t ((a,T)::J) * r = hm φ t (J.refMap see)

def Staged (X : M.Sq m.A.pos) (z) (T : Rule m E) (k total : ℝ) :=
  ∃ (L : Type) (_ : CompleteLattice L) (_ : Ranked L) (_ : CutOK L) (φ : Degree L), ∃ see r,
    Venue V X z T k total φ see r

/-- Full room oracle. -/
structure Campus (X : M.Sq m.A.pos) (z) (φ : Degree Q)
    (see : Rule m E → Q) (r : ℝ) : Prop where
  pos : 0 < r
  bot : see ⊥ = ⊥
  mono : Monotone see
  rank {U} : D.Formula U → rk (see U) = D.mass U X * r
  nonpos (u) : φ u ≤ 0
  price (t : ℝ) {J : CutTilt (Rule m E)} :
    J.Uses D.Formula →
    V.price X z t J * r = hm φ t (J.refMap see)

end OAI.NumberTheory.Langlands.FundamentalCurve.Var
