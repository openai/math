module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Amplification.Amplification
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.TwoSwap
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.Barycenter

/-!
# Scattering a copy at many addresses

*Arithmetic estimates* §D1 averaging and swap.
The wire system used here is the one **after** stabilization:
the supported states are just its ordinary states. In this
(locally) saturated setting adding fresh pools as in Supply.Stack needs
no further stabilization. We give formulas both at finite
stages and in the stack completion.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Reynolds

open OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology SurfaceEnergy
open scoped Classical

open OAI.NumberTheory.Transcendence.Schanuel.Circuit Supply
variable {R : Type 1} [GateSystem R] [Coherent R] {A B : R}
variable {X : R → Type 1} [∀ A, MetricSpace (X A)] [Wires X] [IsometricGates X]

section Pool

/-- A countable pool of like slots, each padded with b. -/
abbrev pile (b : X B) : Stock X PUnit where
  reg _ := B
  pad _ := b

abbrev Seats : PUnit.{2} → Type 1 := fun _ => ULift ℕ

abbrev BackYard (b : X B) (A : R) := (pile b).Stack Seats A

abbrev pans (B : R) := Tray (fun _ => B) Seats

abbrev seat (j : ℕ) : pans B := Tray.one (d := PUnit.unit) ⟨j⟩

variable (b : X B)

/-- Placement and average in the completion. -/
def throwAt (x : X (A ◇ B)) (j : ℕ) : BackYard b A :=
  (pile b).put (seat j) x

def scatter (x : X (A ◇ B)) (n : ℕ) : BackYard b A :=
  av fun j : Fin (n+1) => throwAt b x j.val

/-- Finite-stage average in any tray covering those seats. -/
def handful (x : X (A ◇ B)) (n : ℕ) (t : pans B)
    (h : ∀ j : Fin (n+1), seat j.val ≤ t) : X (A ◇ t.reg) :=
  av fun j : Fin (n+1) => Tray.pad (pile b).pad (h j) x

/-- Pool renaming, unbundled wrapper. -/
abbrev lob (f : ULift.{1} ℕ ↪ ULift.{1} ℕ) : BackYard b A → BackYard b A :=
  (pile b).move (fun _ => f)

def sheltered (n : ℕ) : Set (BackYard b A) :=
  {z | ∀ f : Equiv.Perm (ULift.{1} ℕ), (∀ i, n < i.down → f i = i) →
    lob b f.toEmbedding z = z}

/-- Averaging out B. Number of placements n+1. -/
structure Scatters (x : X (A ◇ B)) : Prop where
  decreases : Antitone (sheltered (A := A) b)
  contains (n) (u : X A) : (pile b).base Seats u ∈ sheltered b n
  projects (n) : Projects (sheltered b n) (throwAt b x 0) (scatter b x n)
  nested {m n} (h : m ≤ n) :
    dist (throwAt b x 0) (scatter b x m) ^ 2 +
      dist (scatter b x m) (scatter b x n) ^ 2 ≤
        dist (throwAt b x 0) (scatter b x n) ^ 2
  convergence :
    ∃ u : X A, Tendsto (scatter b x) atTop (𝓝 ((pile b).base Seats u)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        ∀ (t : pans B) (h : ∀ j : Fin (n+1), seat j.val ≤ t),
          dist (handful b x n t h) (u ⊠ t.box.patch (pile b).pad) < ε
  deletion (L D : Type) [Finite L] [Nonempty L] [Finite D]
      (n : ℕ) (e : L ⊕ D ≃ Fin (n+1)) (u : X A) :
    dist (scatter b x n) (av fun i : L => throwAt b x (e (.inl i)).val) ≤
      Nat.card D * (2 * dist x (u ⊠ b)) / (n + 1 : ℝ)
  rename (f : ULift.{1} ℕ ↪ ULift.{1} ℕ) (n) :
    av (fun j : Fin (n+1) => throwAt b x (f ⟨j.val⟩).down) = lob b f (scatter b x n)
  coverage (n : ℕ) : ∃ t : pans B, ∀ j : Fin (n+1), seat j.val ≤ t
  formula (n : ℕ) (t : pans B) (h : ∀ j : Fin (n+1), seat j.val ≤ t) :
    (pile b).put t (handful b x n t h) = scatter b x n

end Pool

section Dilution
variable [∀ A, Space (X A)]

open scoped unitInterval

abbrev Places (D : Type 1) : D → Type 1 := fun _ => PUnit

/-- Barycenter of disjoint copies of an entire state. The leaf labels
are used to specify the placements (normally one leaf per label).
Only the exact-distance formula needs a hypothesis on the number of leaves. -/
def Dilution (x b : X B) (D : Type 1) [Finite D] [Nonempty D] : Prop :=
  ∃ t : I, (t : ℝ) = (Nat.card D : ℝ)⁻¹ ∧
    ∀ {C} (l : Layout (fun _ => B) (Places D) C),
      let y := av fun i : D => l.patch fun j => if i = j then x else b
      y = l.patch (fun _ => chord b x t) ∧
      (l.bag.card = Nat.card D →
        dist (l.patch fun _ => b) y = dist b x / √(Nat.card D : ℝ))

end Dilution

structure PoolLaws (X : R → Type 1) [∀ A, MetricSpace (X A)] [Wires X] [IsometricGates X]
    [∀ A, Space (X A)] : Prop where
  scatters {A B : R} [Nonempty (X A)] (b : X B) (x : X (A ◇ B))
      (sp : (pile b).Splits Seats A) : Scatters b x
  dilution {B : R} (x b : X B) (D : Type 1) [Finite D] [Nonempty D] : Dilution x b D
  signed {A B : R} (x : X (A ◇ B)) (b : X B)
      (g h : B ⇝ B) (hg : run g b = b) (hh : run h b = b) :
    dist (run (wakeG ⨟ (idG ⨷ g) ⨷ h) (x ⊠ b)) (x ⊠ b) =
      dist (x ⊠ b) (run wakeG (x ⊠ b))

class Scatter : Prop extends TwoSwap where
  pool {R : Type 1} [GateSystem R] [Coherent R]
      (X : R → Type 1) [∀ A, MetricSpace (X A)] [Wires X] [IsometricGates X] [Nice X]
      [∀ A, Space (X A)] [∀ A, CompleteSpace (X A)] :
    PoolLaws X
  fixed {Z : Type 1} [MetricSpace Z] [Space Z] [CompleteSpace Z]
      {G : Type 1} [Group G] [Finite G]
      (T : G → Z → Z) (h : ∀ g, Isometry (T g))
      (hm : ∀ g k x, T (g * k) x = T g (T k x)) (x : Z) :
    Projects {y | ∀ g, T g y = y} x (av fun g => T g x)

end OAI.NumberTheory.Transcendence.PeriodBounds.Reynolds
