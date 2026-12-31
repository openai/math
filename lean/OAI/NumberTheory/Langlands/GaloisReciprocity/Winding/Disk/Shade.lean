module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.Ink
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.Crown
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Track

/-!
# Two-strip geometry

* `Flare`: a polynomial disk with low-depth outer ring.
* `Shade`: for the passive register, high-strip access via a segment of fixed
  duration over such a disk. The shortened endpoint agrees with a common ray
  for low total depth, and with the corresponding literal ray for deep points.
* `Roll`: active register motion agrees with literals through contact depth.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk

open ArithmeticIntersections Mixed BLine
variable {X : Type} [Lattice X] [Ranked X] [BT X]
         {Y : Type} [Lattice Y] [Ranked Y] [BT Y]
         {Z : Type} [Lattice Z] [Ranked Z] [BT Z]

variable {p : Nat.Primes} {Λ : Type}

/-- A polynomial disk with a given center and low outer ring. -/
structure Flare (C : Crown p Λ) (a : ℝ) (x : Cp p) (F : Polynomial (Cp p)) : Prop where
  center : F.eval 0 = x
  small (n : ℕ) : ‖F.coeff n‖ < 1
  outer : ∃ r < 1, ∀ z, ‖z‖ ∈ Set.Ioo r 1 → Real.exp (-a) ≤ C.radius (F.eval z)

/-- Passive path markable via teeth. -/
def Teeth (J : Ink p Y) (o : Y) (g : Ground p → Y) : Prop :=
  ∀ ⦃U⦄, IsOpen U → (∀ z, pt z ∈ U → ‖z‖ < 1) →
    ∀ a : ℝ, J U (fun z => o ⊓ shift (g z) a)

/-- Location on a segment. -/
def shorten [MetricSpace Y] (o y : Y) (s t : ℝ) := interp o y (s/t)

/-- Color of `x` permitted. -/
def Tint (C : Crown p Λ) (m : Λ → ℝ → Y) (L b D : ℝ) (m₀ : ℝ → Y)
    (x : Cp p) (y : Y) : Prop :=
  (C.span x ≤ b → y = m₀ (L * C.span x)) ∧
  (D ≤ C.span x → ∀ i, C.Near x i → y = m i (L * C.span x))

/-- High-strip access. Checkpoints will lie in total depths `(a,b)`, deep is above `D`. -/
def Shade [MetricSpace Y] (C : Crown p Λ) (J : Ink p Y)
    (o : Y) (m : Λ → ℝ → Y) (L D : ℝ) : Prop :=
  (∀ i, Earlier o (m i)) ∧
  ∃ a b m₀, 0 < a ∧ a < b ∧ b ≤ D ∧ Earlier o m₀ ∧
    ∀ ⦃x H⦄, C.At x → a < C.span x → C.span x < H →
      ∃ (F : Polynomial (Cp p)) (g : Ground p → Y),
        Flare C a x F ∧ Teeth J o g ∧
        ∀ z, ‖z‖ < 1 →
          let w := F.eval z.sharp
          C.At w → C.span w < H →
            Tint C m L b D m₀ w (shorten o (g z) (L*C.span w) (L*H))

/-- Active motion. Depth parameter is log depth. -/
structure Roll (C : Crown p Λ) (I : Ink p X)
    (o : X) (r : Λ → ℝ → X) (R : AinfC p → ℝ → X) : Prop where
  draws : Draws I R
  anti {y} : IsRoot y → AntitoneOn (R y) (Set.Ici 0)
  zero {y} : IsRoot y → R y 0 = o
  atDepth {y i t} : IsRoot y → i ∈ C.tips → 0 < t →
    dist (theta p y) (C.root i) ≤ Real.exp (-t) → R y t = r i t

/-- Probe addresses at depth between d and 2d, motion through 3d. -/
def probes (p : Nat.Primes) (R : AinfC p → ℝ → X) (w : Cp p) (d : ℝ) : Set X :=
  {x | ∃ y t, IsRoot y ∧ t ∈ Set.Icc d (2*d) ∧
    dist (theta p y) w = Real.exp (-t) ∧ x = R y (3*d)}

/-- Propagation theorem. Given an active motion and a two-strip coloring,
barriers transmit to probes at sufficiently deep addresses. -/
class ShadeAPI : Prop where
  shield {X : Type} [Lattice X] [Ranked X] [BT X]
    {Y : Type} [Lattice Y] [Ranked Y] [BT Y] [MetricSpace Y] [BTMetric Y] [BT.Flat Y]
    {Z : Type} [Lattice Z] [Ranked Z] [BT Z] [BT.Charted Z]
    {p : Nat.Primes} {Λ : Type} [Fintype Λ] {C : Crown p Λ} {i τ d}
    {P : BT.Product X Y Z} {I : Ink p X} {J : Ink p Y} {o r R q m L D A} :
    Partner P I J → Roll C I o r R → Shade C J q m L D → 0 < L →
    C.Light τ → i ∈ C.tips → τ < d → D ≤ d → 0 ≤ A →
      Shield P o q r m L A i (C.leaf i d) (probes p R (C.root i) d)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk
