module

public import OAI.NumberTheory.Transcendence.Schanuel.DiskExit.Lattice
public import OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.Register.Digits

/-! # Metric comparison for elliptic returns

Label `i:X` has elliptic coordinate `x i`. Screen is the extra
dyadic grid pair. Temperatures labels 0, screen 1.

On ℍ we would like an arena-valued W-holomorphic function. Desired
value at τ: a center formed by lattice exits ("portrait"). We allow
any good modular chart γ (imaginary part Y≥1/2); run elliptic
coordinates there, reading screen plus nearest integer pair (back
in original coordinates, then mod grid side).
No choice needed: instead we state existence of a defect `D τ a`
with properties as if distance from a point in an extension.
`disk` is as if that point were W-holomorphic.
`exacting` says all those portraits have low defect (given exits
close enough), at cost from `tariff` plus failures.

`HasComparison` asserts the uniform statement for any MatrixAction; input x
off lattice, level d. This abstracts what we need from quantum
theta. DiskExit existence itself is separate. -/

@[expose] public section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticTwist

open UpperHalfPlane Filter
open scoped Topology

open CAT MeasureTheory Metric
open scoped MatrixGroups unitInterval

abbrev Screen (n : ℕ) := Chip n (Fin 2)

def digit (n : ℕ) (i : IntRow) : Screen n := fun r => (i r : ℤ)

lemma digit_zero (n) : digit n 0 = 0 := by ext; simp [digit]

def tariff (τ : ℍ) (n d : ℕ) : ℝ := τ.im + (4 + n + Real.log d)

def reticle {X : Type} (n : ℕ) (γ : SL(2, ℤ)) (j : X → IntRow) (xa : X × Screen n) :
    Screen n := xa.2 + digit n (shift γ⁻¹ (j xa.1))

variable {X : Type} [Alphabet X]

def reading (A : StateSpace) (n : ℕ) (γ : SL(2, ℤ)) (j : X → IntRow) : A (X × Screen n) :=
  A.read (reticle n γ j) 1

lemma reading_zero (A : StateSpace) (n : ℕ) (γ : SL(2, ℤ)) :
    reading A n γ (0 : X → IntRow) = A.read Prod.snd 1 := by
  have h : reticle n γ (0 : X → IntRow) = Prod.snd := by
    funext
    simp [reticle, shift, digit_zero]
  rw [reading,h]

def portrait (A : StateSpace) (n : ℕ) (γ : SL(2, ℤ))
    {τ r z B ε} (P : DiskExit.SimultaneousExit X τ r z B ε) : A (X × Screen n) :=
  wCenter (P.loop (reading A n γ) (reading A n γ 0))

structure Proxy (A : StateSpace) (k K : ℝ) (n d : ℕ) (x : X → Row) where
  D : ℍ → A (X × Screen n) → ℝ
  nonneg (τ) (a) : 0 ≤ D τ a
  upper (τ) (a b) : D τ a ≤ D τ b + dist b a
  lower (τ) (a b) : dist a b ≤ D τ a + D τ b
  convex (τ) (a b) (t : I) :
    D τ (chord a b t) ≤ (1 - (t : ℝ)) * D τ a + t * D τ b
  disk (t : ℂ → ℍ) (tc : ContinuousOn (fun z => (t z : ℂ)) (closedBall 0 1))
    (td : DifferentiableOn ℂ (fun z => (t z : ℂ)) (ball 0 1))
    (u : C(Circle, A (X × Screen n))) :
    Continuous (fun z : Circle => D (t z) (u z)) ∧
      D (t 0) (wCenter u) ≤ ∫ z : Circle, D (t z) (u z) ∂circleMeasure
  rough (τ : ℍ) (γ : SL(2, ℤ)) (ht : 1/2 ≤ (γ • τ).im) :
    D τ (A.read Prod.snd 1) ≤ K * (tariff (γ • τ) n d / k + √(width X))
  exacting (τ : ℍ) (γ : SL(2, ℤ)) (ht : 1/2 ≤ (γ • τ).im)
    {L : ℝ} (large : K * (tariff (γ • τ) n d + k) ≤ L)
    {B ε : ℝ} (P : DiskExit.SimultaneousExit X (γ • τ) (Real.exp (-L))
      (fun i => arg (γ • τ) (move γ (x i))) B ε) :
    D τ (portrait A n γ P) ≤
      K * (L/k + √(width X) * ε)

def HasComparison : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∃ K : ℝ, 1 ≤ K ∧
    ∀ (A : StateSpace) (k : ℝ), MatrixAction A k C →
      ∀ (n d : ℕ) (X : Type) [Alphabet X] (x : X → Row),
        0 < d → (∀ i, Off (x i)) → (∀ i, Level d (x i)) →
          Nonempty (Proxy A k K n d x)
