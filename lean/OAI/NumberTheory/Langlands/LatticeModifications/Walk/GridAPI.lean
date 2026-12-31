module

public import OAI.NumberTheory.Langlands.LatticeModifications.Walk.API
public import OAI.NumberTheory.Langlands.WalkNFlag
public import OAI.NumberTheory.Langlands.FlagSeparation
public import OAI.NumberTheory.Langlands.AbelEnd
public import Mathlib.LinearAlgebra.Span.Defs

/-!
# Pointer grid interface

P4, law:pointer-bound. Multiplexed polynomial gate
requests that suffice to trigger the pointer variance lemma.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Walk

open InformationTheory.Langlands

namespace Grid
open NFlag

def bits (m u : ℕ) : ℕ := m * (2 ^ u - 1)

variable {I Y R : Type} [Finite I] [Finite Y] [Finite R]
  {Λ : Type} [CommRing Λ]

section
variable {C : Ac} {W : C} (φ : Λ →+* Mor W W)

def iso (a : Λˣ) : IsoA W W where
  hom := φ a
  inv := φ (a⁻¹ : Λˣ)
  hom_inv := by
    rw [← Mor.mul_def, ← map_mul, Units.inv_mul, map_one]; rfl
  inv_hom := by
    rw [← Mor.mul_def, ← map_mul, Units.mul_inv, map_one]; rfl

/-- The diagonal shift; the index Y selects the unit. -/
def shift (s : Y → Λˣ) :
    IsoA (copies (Y × R) W) (copies (Y × R) W) :=
  bipro.iso (fun j => iso φ (s j.1))

/-- Matrix operation with Λ entries. -/
def op (g : Matrix I I Λ) : Mor (copies I W) (copies I W) :=
  bipro.matrix (fun j i => φ (g j i))

/-- Invariance under scalar Λ. -/
def Invariant [Abel C] {n} (H : NFlag n (Sb (copies I W))) : Prop :=
  ∀ a, Loss (bipro.map (fun _ => φ a)) H H 0

/-- Leaf inputs. Mutual score inclusion with a separated comparison flag
on the reservoir; finite-cost gates. Use heap indices 1-based. -/
structure Leaf [Abel C] [Measured C] (B D m u i : ℕ)
    (b : KraftBook (ℕ → Matrix (Y × R) (Y × R) Λ)) {n : ℕ}
    (H : NFlag n (Sb (copies (Y × R) W))) (Z : NFlag n (Sb (copies R W))) : Prop where
  invH : Invariant φ H
  invZ : Invariant φ Z
  lower : (bits m u : ℝ) ≤ B * Z.switchRms ^ 2
  forward : Loss (aid _) H (Z.replicate Y) D
  backward : Loss (aid _) (Z.replicate Y) H D
  gate : b.All (fun g k => Loss (op φ (g i)) H H (B * (k+1)))

end

def Works (B D m p u : ℕ) (s : Y → Λˣ)
    (b : KraftBook (ℕ → Matrix (Y × R) (Y × R) Λ)) : Prop :=
  ∀ {C : Ac.{0}} [Abel C] [Measured C] [QLinear C]
    {W : C}, 0 < len C W → ∀ (φ : Λ →+* Mor W W)
    {n} (F : ℕ → NFlag n (Sb (copies (Y × R) W))),
    (∀ i, 2 ≤ i → i < 2 * 2 ^ p →
      Loss (aid _) (F i) (F (i/2)) B ∧ Loss (aid _) (F (i/2)) (F i) B) →
    (∀ i, 2 ^ p ≤ i → i < 2 * 2 ^ p →
      ∃ Z, Leaf φ B D m u i b (F i) Z) →
    PointerData m p B (shift φ s).sub usualRank (fun i => (F i).state)

end Grid

/-- Multiplex request for the pointer grid.

First pick block size m; after p (outer experiment) and units are fixed
there is a finite entry alphabet over ℚ. Then pick any comparison loss D,
then the reservoir indexed by u sufficiently large. The book can depend
on all these parameters, but works for any subsequent action and flags.
-/
def PointerGrid : Prop :=
  ∀ B : ℕ, 0 < B → ∃ m, 1000 * (B+1) ≤ m ∧
    ∀ p (Y : Type) [Finite Y], Nat.card Y = 2 ^ spanN m p →
    ∀ (Λ : Type) [CommRing Λ] [Algebra ℚ Λ] (s : Y → Λˣ),
    (∀ y z, y ≠ z → IsUnit ((s y : Λ) - (s z : Λ))) →
    ∃ T : Set Λ, T.Finite ∧
      ∀ D : ℕ, ∀ᶠ u in Filter.atTop, ∀ (R : Type) [Finite R],
      Nat.card R = 2 ^ Grid.bits m u →
      ∃ b : KraftBook (ℕ → Matrix (Y × R) (Y × R) Λ),
        b.All (fun g _ => ∀ i j k, g i j k ∈ Submodule.span ℚ T) ∧
        Grid.Works B D m p u s b

end OAI.NumberTheory.Langlands.LatticeModifications.Walk
