module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.Shade

/-!
# Amplification by a fan of roots

Here a time unit is the desired probe depth d.

A `Fan` is a central lift and a sequence of its smaller-depth perturbations,
depths decreasing, all less than 1. `Spread` asks an estimate on joining
ramp endpoints at a future time M from an initial batch of those perturbations.
The targeted overlap tax is the sum, over pairs, of their smaller depth
times squared ramp slope times the cash unit.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk

open ArithmeticGeometry.Langlands

open ArithmeticIntersections Mixed

/-- Perturbation data. -/
structure Fan (p : Nat.Primes) where
  base : AinfC p
  c : ℕ → Ground p
  /-- Depth in time units. -/
  t : ℕ → ℝ

variable {p : Nat.Primes}

def Fan.tip (f : Fan p) (i) := f.base + cpTeich (f.c i)

structure Fan.OK (d : ℝ) (w : Cp p) (f : Fan p) : Prop where
  pos : 0 < d
  root : IsRoot f.base
  center : theta p f.base = w
  norm (i) : ‖f.c i‖ = Real.exp (-(d*f.t i))
  anti : Antitone f.t
  bounds (i) : f.t i ∈ Set.Ioo 0 1
  rat (i) : ∃ q : ℚ, f.t i = q

variable {X : Type} [Lattice X] [Ranked X] [BT X]

/-- The hinge law for a negative unit ramp in given price and cash units. -/
def Hinge (V β : ℝ) (r : ℝ → X) : Prop :=
  ∀ ⦃s t a : ℝ⦄, 0 ≤ s → s ≤ t → a ∈ Set.Icc 0 1 →
    gap (shift (r t) (V * (a * (t-s)))) (r s) = β * (a^2/2 * (t-s))

def stack (x : X) (y : ℕ → X) : ℕ → X
  | 0 => x
  | n+1 => stack x y n ⊔ y n

def gain (x : X) (y : ℕ → X) (n : ℕ) := rk (stack x y n) - rk x

/-- Tax from all pairs: pay duration at the larger index. -/
def tax (t : ℕ → ℝ) (a : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, a^2 * i * t i

/-- Spread estimate to within excess factor 1+δ. -/
structure Spread (f : Fan p) (o : X) (r : AinfC p → ℝ → X) (V β δ : ℝ) : Prop where
  pos : 0 < β
  hinge {y} : IsRoot y → Hinge V β (r y)
  join (n : ℕ) : 2 ≤ n → ∀ M a : ℝ, 0 < M → n * a = 1 →
    β * (n * (a^2/2 * M) - (1+δ) * tax f.t a n) ≤
      gain o (fun i => shift (r (f.tip i) M) (V * (a*M))) n

/-- Recovery theorem for sufficiently tight spread, uniformly across motions. -/
class SpreadAPI : Prop where
  recover {p : Nat.Primes} {Λ : Type} {C : Crown p Λ} {i d} {f : Fan p} :
    i ∈ C.tips → f.OK d (C.root i) → ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ {X : Type} [Lattice X] [Ranked X] [BT X] {I : Ink p X} {o r R V β},
          InkOK I → Roll C I o r R →
          Spread f o (fun y t => R y (d*t)) V β δ →
            Catch (shift o (-V)) (probes p R (C.root i) d) (r i d) (β*ε)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk
