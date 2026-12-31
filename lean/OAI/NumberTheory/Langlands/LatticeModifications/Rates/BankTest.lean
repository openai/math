module

public import OAI.NumberTheory.Langlands.LatticeModifications.RayBeam
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Negative
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Reel
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Beta
public import OAI.NumberTheory.Langlands.RayDefs

/-!
# Test pulses on banks

Paper 4, §36, numerical criteria for masking coverage, and
for pricing with radial probes and sparse/far tests ('Low').

* A bank here means a group (finitely many rows) of working registers
  amassed in order to price. Its label is `A`.
* `r` = clock factor, `workerClock m`, M² times the worker amplitude.
* Bank signal x(t) = position in state space at row time t (i.e. at
  time t/r of the voltage ray).
* Each signal on the bank is at energy `E` (variance exactly `E/r`).
* `B` size cap, `u` physical fee unit.

This file only sets up the predicates. No masks here.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open EN Real

/-- Rate r. -/
def workerClock (m : Micro) : ℝ := m.M ^ 2 * m.workerAmp

lemma workerClock_pos (m : Micro) : 0 < workerClock m := by
  unfold workerClock
  positivity

positivity_by workerClock _ using workerClock_pos

/-- Scope of analytic pricing. The unit u can be arbitrary. -/
structure Counter (B u H : ℝ) : Prop where
  pos : 0 < u
  lower : u / B ≤ H
  upper : H ≤ u * B

variable {K : LabelKit} {G : Geo K} {A : Lab K}

abbrev Echo (G : Geo K) (A : Lab K) := RayBeam (State G A)

def Echo.energy (x : Echo G A) (m : Micro) : ℝ :=
  workerClock m * x.variance

/-- Family of detecting rays, each with a threshold loss. -/
structure Net (G : Geo K) (A : Lab K) where
  Idx : Type
  [fin : Fintype Idx]
  ray : Idx → Echo G A
  loss : Idx → ℝ

attribute [instance] Net.fin

namespace Net

def empty : Net G A where
  Idx := Empty
  ray := Empty.elim
  loss := Empty.elim

variable (n : Net G A)

structure Fits (m : Micro) (E : ℝ) : Prop where
  count : Fintype.card n.Idx ≤ pot m.M 0.0001
  energy : ∀ i, (n.ray i).energy m = E

set_option backward.isDefEq.respectTransparency.types false in
lemma fits_empty (m : Micro) (E : ℝ) : (empty (G := G) (A := A)).Fits m E :=
  ⟨by simpa [empty] using (pot_pos _ _).le, fun i => Empty.elim i⟩

/-- Extend the detected family by a test ray. -/
def add (x : Echo G A) (l : ℝ) : Net G A where
  Idx := Option n.Idx
  ray i := i.elim x n.ray
  loss i := i.elim l n.loss

/-- Sparse criterion (will use a prescribed minimum sparsity budget). -/
def Sparse (m : Micro) (E e : ℝ) : Prop :=
  ∃ a, e ≤ a ∧ (∀ i, n.loss i ≤ a) ∧
    Negative (workerClock m) E a 0 (fun i => (n.ray i).point)

end Net

/-- Coverage by a single detector y with loss w, on sample x.
At trial row time T and fraction f. -/
def RingFee (m : Micro) (x y : Echo G A) (w T f : ℝ) : ℝ :=
  T * f * (w - workerClock m * dist (x.point T) (y.point T)^2 / T^2 / (2*(1-f)))

/-- Creditable coverage by a single detector. -/
def Rings (m : Micro) (B u : ℝ) (x y : Echo G A) (w l : ℝ) : Prop :=
  ∃ T f, 0 < T ∧ T ≤ B ^ 3 * u ∧ 0 < f ∧ f < 1 ∧ l ≤ RingFee m x y w T f

/-- Coverage by some member, or zero fee. -/
def Net.Covers (n : Net G A) (m : Micro) (B u : ℝ) (x : Echo G A) (l : ℝ) : Prop :=
  l ≤ 0 ∨ ∃ i, Rings m B u x (n.ray i) (n.loss i) l

/-- Radial probe: a path through twice the pricing point. -/
structure Radial (G : Geo K) (A : Lab K) where
  tip : State G A
  rebate : ℝ

namespace Radial

variable (p : Radial G A)

structure Fits (n : Net G A) (m : Micro) (B u E : ℝ) : Prop where
  single : Subsingleton n.Idx
  size : √(workerClock m) * dist 0 p.tip ≤ B ^ 3 * u
  /-- At b (halfway on probe), detector-cut survival faces outward:
  Chernoff certificate against detector displacement P at time t,
  and outward displacement Q. Use v P/t + a (P−Q)/t. -/
  clear (i : n.Idx) : ∃ t v a : ℝ, 0 < t ∧ 0 ≤ v ∧ 0 ≤ a ∧
    let r := workerClock m
    let D := (9/4) * r * dist ((n.ray i).point (2*t)) p.tip ^ 2 / t^2
    let S := r * dist 0 p.tip ^ 2 / (4*t^2)
    E/2 + 1/B^10 + (v^2 * E + a*v*(E-S+D) + a^2 * D)/2 ≤
      (v+a) * (E-n.loss i) - a * (p.rebate + u/B^3)/t

/-- Price curve. -/
def price (m : Micro) (x : Echo G A) (t : ℝ) : ℝ :=
  workerClock m * beta (titsEnd x.point) 0 (interp 0 p.tip (t/2)) - t * p.rebate

/-- Both one-sided secant slopes bracket 0 to high precision. -/
def Live (m : Micro) (B u : ℝ) (x : Echo G A) : Prop :=
  ∃ a, 0 < a ∧ a ≤ 1 ∧
    p.price m x 1 ≤ p.price m x (1+a) + a * (u/B^4) ∧
    p.price m x 1 ≤ p.price m x (1-a) + a * (u/B^4)

end Radial

/-- Bank test, with radial or sparse mode. -/
structure BankTest (G : Geo K) (A : Lab K) where
  net : Net G A
  probe : Option (Radial G A)

namespace BankTest

def sparse (n : Net G A) : BankTest G A := ⟨n, none⟩

def radial (n : Net G A) (p : Radial G A) : BankTest G A := ⟨n, some p⟩

variable (b : BankTest G A)

structure Fits (m : Micro) (B u E : ℝ) : Prop where
  net : b.net.Fits m E
  probe : ∀ p ∈ b.probe, p.Fits b.net m B u E

def Low (m : Micro) (B u : ℝ) (x : Echo G A) (l : ℝ) : Prop :=
  b.net.Covers m B u x l ∨ ∃ p ∈ b.probe, l ≤ p.price m x 1

def High (m : Micro) (B u E : ℝ) (x : Echo G A) (h : ℝ) : Prop :=
  match b.probe with
  | none => (b.net.add x 0).Sparse m E (1/B^10) ∧ 0 ≤ h
  | some p => p.Live m B u x ∧ p.price m x 1 ≤ h

end BankTest

/-- Prices via a list of bank tests.
Subtract tolerance u/B for lower price, add for upper price.
Vacuous options zero and window width. -/
structure BankFees (m : Micro) (B u H : ℝ)
    {ι : Type} [Fintype ι] {A : ι → Lab K}
    (b : ∀ i, BankTest G (A i)) (E : ι → ℝ) (x : ∀ i, Echo G (A i)) (l h : ℝ) : Prop where
  low : l ≤ 0 ∨ ∃ f : ι → ℝ, (∀ i, (b i).Low m B u (x i) (f i)) ∧
    l + u / B ≤ ∑ i, f i
  high : H ≤ h ∨ ∃ f : ι → ℝ, (∀ i, (b i).High m B u (E i) (x i) (f i)) ∧
    (∑ i, f i) + u / B ≤ h

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
