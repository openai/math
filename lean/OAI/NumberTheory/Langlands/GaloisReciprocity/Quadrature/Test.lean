module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature.Blend
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Capacity tests

Numeric hypotheses for the abstract capacity lemma.
-/

@[expose] public section

noncomputable section

open Function Matrix
open scoped BigOperators ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature


/-- Response weights (or true fractions). -/
structure Mass (I : Type) [Fintype I] where
  w : I → ℝ
  nonneg (i) : 0 ≤ w i
  sum : ∑ i, w i = 1

/-- Spectral data for one test family. -/
structure Probe (I : Type) [Fintype I] (n : ℕ) where
  u : I → Circle
  shift : Fin n → ℤ
  b : Mass I
  target : I

abbrev Slab (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev Vec (n : ℕ) := EuclideanSpace ℂ (Fin n)
abbrev Column (n : ℕ) := Matrix (Fin n) Unit ℂ

variable {n : ℕ} {I : Type} [Fintype I]

def euclid (x : Column n) : Vec n := WithLp.toLp 2 (fun j => x j ())

namespace Probe

variable (s : Probe I n)

def v (i : I) : Column n := of fun j _ => (s.u i : ℂ) ^ (-s.shift j)

def C : Slab n := ∑ i, s.b.w i • (s.v i * (s.v i)ᴴ)

def competitors : Submodule ℂ (Vec n) :=
  Submodule.span ℂ (Set.range fun i : {i // i ≠ s.target} => euclid (s.v i))

/-- Column relation space (called U† there). -/
def relations := s.competitorsᗮ

def t := Module.finrank ℂ s.competitors

def q := Module.finrank ℂ s.relations

def markers (W : Slab n) := s.relations.map Wᴴ.toEuclideanLin

def projection (W : Slab n) : Slab n :=
  toEuclideanLin.symm (s.markers W).starProjection.toLinearMap


def Selected (a : Blend (Fin n)) : Prop := Selects a.w s.shift s.u s.target

end Probe

/-- Numbers fixed throughout the dense family of tests.
`first` is matrix of means, `second` matrix of mean absolute squares;
R is their r_Ω and M the claimed target mass. -/
structure Panel (n : ℕ) where
  first : Slab n
  second : Matrix (Fin n) (Fin n) ℝ
  diag₁ (j) : first j j = 1
  diag₂ (j) : second j j = 1
  R : ℝ
  nonneg : 0 ≤ R
  M : ℝ
  error : Fin n → ℝ

def Panel.slack (p : Panel n) (a : Blend (Fin n)) := ∑ j, a.w j * p.error j

/-- Would-be mean |K_jk−z|². -/
def Panel.miss (p : Panel n) (j k) (z : ℂ) :=
  p.second j k - 2 * (p.first j k * conj z).re + ‖z‖^2

def discrepancySq (s : Probe I n) (p : Panel n) (a : Blend (Fin n)) :=
  ∑ j, ∑ k, a.w j * a.w k * p.miss j k (s.C j k)

def discrepancy (s : Probe I n) (p : Panel n) (a : Blend (Fin n)) :=
  Real.sqrt (discrepancySq s p a)

def tr (W : Slab n) := W.trace.re

def gram (W : Slab n) := W * Wᴴ

def rowAt (W : Slab n) (j : Fin n) : Matrix Unit (Fin n) ℂ :=
  of fun _ k => W j k

def atom (W : Slab n) (j) := (rowAt W j)ᴴ * rowAt W j

def factor (W : Slab n) (j) := (1 + (gram W j j).re)⁻¹


/-- Needed inputs to M are atoms and P itself. -/
def label (W P : Slab n) : Option (Fin n) → Slab n
  | some j => atom W j
  | none => P

/-- Tiny portion of a joint grid needed for one ±W pair of tests.
X_j here represents X_j(w_j) (positive sign). -/
structure Table (n : ℕ) where
  V : Type
  [add : AddCommGroup V]
  [space : Module ℝ V]
  pair : V →ₗ[ℝ] V →ₗ[ℝ] ℝ
  symm (x y) : pair x y = pair y x
  U : Fin n → V
  X : Fin n → V
  M : Option (Fin n) → V
  E : V

attribute [instance] Table.add Table.space

namespace Table

variable (g : Table n)

structure Fits (p : Panel n) (W P : Slab n) : Prop where
  uu (j k) : g.pair (g.U j) (g.U k) = p.second j k
  xx (j k) : g.pair (g.X j) (g.X k) = (p.first j k * conj (gram W j k)).re
  ee : g.pair g.E g.E = p.R
  ue (j) : g.pair (g.U j) g.E ≤ p.M + p.error j
  um (j h) : g.pair (g.U j) (g.M h) = 0
  em (h) : g.pair g.E (g.M h) = 0
  mm (h h') : g.pair (g.M h) (g.M h') = tr (label W P h * label W P h')

def D (W : Slab n) (r : ℝ) (j) :=
  factor W j • (g.U j + r • g.X j + g.M (some j))


def F := g.E + g.M none

/-- Numeric shadow of adjoining J.
u is list of pairings ⟨J,D_j⟩; a is ⟨J,S⟩, b is ⟨J,F⟩.
x,y,z are distances J-S, J-F, S-F; cosine identities use
⟨J,J⟩=n. Superadditivity is needed just for S, the sum of D_j. -/
def Reading (D : Fin n → g.V) (q : ℕ) : Prop :=
  let S := ∑ j, D j
  ∃ (u : Fin n → ℝ) (a b x y z : ℝ),
    (∀ j, 1 ≤ u j) ∧ (q:ℝ) ≤ b ∧ (∑ j, u j) ≤ a ∧
    x^2 = n + g.pair S S - 2 * a ∧
    y^2 = n + g.pair g.F g.F - 2 * b ∧
    z^2 = g.pair S S + g.pair g.F g.F - 2 * g.pair S g.F ∧
    0 ≤ z ∧ z ≤ x + y

def Both (W : Slab n) (q : ℕ) : Prop :=
  g.Reading (g.D W (Real.sqrt 2)) q ∧ g.Reading (g.D W (-Real.sqrt 2)) q

end Table


def Lower (W : Slab n) : Prop := ∀ ⦃j k⦄, j < k → W j k = 0

/-- Numeric hypotheses. At a dense set of lower triangular invertible
W there are tables with the right pairings and joint readings
for both signs, tested with projection onto W†(relations). -/
def Tested (s : Probe I n) (p : Panel n) : Prop :=
  ∀ W, Lower W → IsUnit W →
    W ∈ closure {A : Slab n | Lower A ∧ IsUnit A ∧ ∃ g : Table n,
      g.Fits p A (s.projection A) ∧ g.Both A s.q}

/-- Availability with arbitrarily small discrepancy and slack;
R can even vary boundedly. -/
def Accurate (s : Probe I n) (a : Blend (Fin n)) (m : ℝ) : Prop :=
  ∃ R : ℝ, ∀ ε : ℝ, 0 < ε → ∃ p : Panel n,
    Tested s p ∧ p.M = m ∧ p.R ≤ R ∧ discrepancy s p a ≤ ε ∧ p.slack a ≤ ε

end OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature
