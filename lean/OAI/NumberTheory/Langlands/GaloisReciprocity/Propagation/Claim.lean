module

public import OAI.NumberTheory.Langlands.GField
public import OAI.NumberTheory.Langlands.PlacesFrobenius
public import OAI.NumberTheory.Langlands.PNT.Primes
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.Topology.Instances.AddCircle.Real

/-! Propagation of additive characters: statement interface for
`height:thm:propagation`. Uses a two-party presentation of the phase.
E.g., in the manuscript setting of a finite ring `R`, take

* `Y = R^r`, so `log|Y| = r log|R| = O(n)`;
* `b g = B(g)`;
* `χ h` additive character from dotting with row `A(h)` and applying ψ;
* `phase p` the desired value ψ(c(F_p)), independent of Frobenius
  choice by conjugacy and class function.

Then the multiplication relation in the premise follows from factorization
at (g,h) with h = F_p * g.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation

open Real
open Filter Asymptotics

structure Trial where
  t : ℝ
  n : ℝ
  m : ℝ
  δ : ℝ
  /-- Finite Galois extension of ℚ. -/
  K : GField
  Y : Type
  [group : AddCommGroup Y]
  [finite : Finite Y]
  b : K.G → Y
  χ : K.G → Y →+ UnitAddCircle
  phase : Nat.Primes → UnitAddCircle

attribute [instance] Trial.group Trial.finite

namespace Trial
variable (d : Trial)

def lam := d.m / d.n

def logRoot := log |(NumberField.discr d.K : ℝ)| / d.K.d


def Small (p : Nat.Primes) : Prop := ‖d.phase p‖ ≤ exp (-2*d.m)

def Spike (C : ℝ) (p : Nat.Primes) : Prop :=
  ‖d.phase p‖ ∈ Set.Icc (C⁻¹ * exp (-d.m)) (C * exp (-d.m))

open Classical in
def failures : Finset Nat.Primes :=
  (PNT.primes.window (Set.Icc (d.t - 1) d.t)).filter (fun p => ¬d.Small p)

open Classical in
def spikes (C : ℝ) : Finset Nat.Primes :=
  (PNT.primes.window (Set.Icc d.t (d.t + d.δ))).filter (d.Spike C)

theorem mem_failures (p) :
    p ∈ d.failures ↔ log p.val ∈ Set.Icc (d.t - 1) d.t ∧ ¬ d.Small p := by
  classical
  rw [failures, Finset.mem_filter, PNT.primes.mem_window bddAbove_Icc, PNT.primes_L]

theorem mem_spikes (C p) :
    p ∈ d.spikes C ↔ log p.val ∈ Set.Icc d.t (d.t + d.δ) ∧ d.Spike C p := by
  classical
  rw [spikes, Finset.mem_filter, PNT.primes.mem_window bddAbove_Icc, PNT.primes_L]

/-- Single-trial assumptions. -/
structure Valid (S : Finset Nat.Primes) (C : ℝ) : Prop where
  unram (v : FinPlace d.K) : v.p ∉ S → v.ramIdx ℚ = 1
  factor (v : FinPlace d.K) (hv : v.p ∉ S) (g : d.K.G) :
    d.χ (v.arFrob ℚ * g) (d.b g) = d.phase v.p
  size : log (Nat.card d.Y) ≤ C * d.n
  lam : d.lam ≤ C
  pos : 0 < d.δ

end Trial

def weight (p : Nat.Primes) : ℝ := log p.val / p.val

def mass (Q : Finset Nat.Primes) : ℝ := ∑ p ∈ Q, weight p

def Moderate (t x : ℕ → ℝ) : Prop :=
  ∀ c > (0:ℝ), ∀ᶠ i in atTop, |x i| ≤ exp (c * t i)

def Negligible (t x : ℕ → ℝ) : Prop :=
  ∃ c > (0:ℝ), ∀ᶠ i in atTop, |x i| ≤ exp (-c * t i)


structure Regime (d : ℕ → Trial) (S : Finset Nat.Primes) (B : ℝ) : Prop where
  bound : 1 ≤ B
  valid : ∀ᶠ i in atTop, (d i).Valid S B
  t : Tendsto (fun i => (d i).t) atTop atTop
  n : Tendsto (fun i => (d i).n) atTop atTop
  m : Tendsto (fun i => (d i).m) atTop atTop
  mod_n : Moderate (fun i => (d i).t) (fun i => (d i).n)
  mod_root : Moderate (fun i => (d i).t) (fun i => (d i).logRoot)
  scale : (fun i => (√(d i).m)⁻¹) =o[atTop] (fun i => (d i).lam)
  width : (fun i => (d i).δ) =o[atTop] (fun i => (d i).lam)
  few : (fun i => mass (d i).failures) =o[atTop] (fun i => (d i).lam ^ 2)

/-- `height:thm:propagation`. -/
def Claim : Prop :=
  ∀ (d : ℕ → Trial) (S : Finset Nat.Primes) (B : ℝ), Regime d S B →
  ∀ C ≥ 1, Negligible (fun i => (d i).t) (fun i => mass ((d i).spikes C))

