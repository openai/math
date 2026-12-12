module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.ListPrices
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.PairingEstimate

/-!
# The pairing trick even in whole-register coordinates
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel Circuit ComplexGL Shear CAT Filter Topology
open scoped Alphabet unitInterval

open Presentation

variable {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]

open scoped BigOperators

structure JointEstimates (Q : Type) [Fintype Q] [DecidableEq Q] [Nonempty Q] : Prop where
  shear {i j : Q} (e : i ≠ j) (w : ℂ) :
    drone (additive e w) = 0
  phase (w : Q → ℂ) (h : CuspComparison.EvenList w) (c z : ℂ) :
    drone (wave (fun q => c * (z * w q))) = 0
  blocks (R : Type) [Fintype R] [DecidableEq R] [Nonempty R]
    (g : Q → ComplexGL R) : drone (block g) = 𝔼 q, drone (g q)
  spreadGates (F : ThermalInput) (n : ℕ) (i : F.ι) (g : Site F n i → ComplexGL Q) :
    drone (spread F n i g) = ∑ j, drone (g j)
  full (F : ThermalInput) (n : ℕ) (i : F.ι) (g : Site F n i → ComplexGL Q)
    (x y : F.page n Q i) :
    level (spread F n i g) x y = ∏ j, level (g j) (x j) (y j)

abbrev bitRegister (F : ThermalInput) : Safe F.b.arch :=
  .mkOf _ (fun _ => Bit)

variable [InterpolationSystem] [Digit] (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]
local notation "Raw" => Dome F.C F.Bin

structure IntegralVariation : Prop where
  warm : (bitRegister F).Warm ∧ (bitRegister F).rate = 0
  shear {X Y : Safe F.b.arch} {i j : ∀ t, Y t} (e : ∀ t, i t ≠ j t)
    (w : ∀ t, X t → ℂ) (C : ℝ) (h : ∀ t x, ‖w t x‖ ≤ C) :
    let g := Tube.blocks (fun t x => additive (e t) (w t x))
    Light g ∧ peak g = 0
  bit {X : Safe F.b.arch} (a : Raw X) {l : ℝ} (tap : DigitWindows l a) (u : ℝ)
    (g : ∀ t, X t → ComplexGL ((bitRegister F) t)) (h : Light (Tube.blocks g)) :
    fare (a ⊠ diagonalTap (bitRegister F) u) (Tube.blocks g) ≤ peak (Tube.blocks g)
  append {X Y : Safe F.b.arch} (Z : Safe F.b.arch)
    (g : ∀ t, X t → ComplexGL (Y t)) (h : BoundedSurj (Tube.blocks g)) :
    let d := glide (Tube.blocks g) ⨷ idG (A := Z)
    let z := Tube.blocks (fun t x => (g t x).kronecker (1 : ComplexGL (Z t)))
    BoundedSurj z ∧ glide z = invG assocG ⨟ d ⨟ assocG
  prepend {X Y : Safe F.b.arch} (Z : Safe F.b.arch)
    (g : ∀ t, X t → ComplexGL (Y t)) (h : BoundedSurj (Tube.blocks g)) :
    let w : X ◇ (Y ◇ Z) ⇝ X ◇ (Z ◇ Y) := idG ⨷ swapG
    let z := Tube.blocks (fun t x => (g t x).kronecker (1 : ComplexGL (Z t)))
    let z' := Tube.blocks (fun t x => (1 : ComplexGL (Z t)).kronecker (g t x))
    BoundedSurj z' ∧ glide z' = invG w ⨟ glide z ⨟ w

structure Whole : Prop where
  drone (Q : Type) [Fintype Q] [DecidableEq Q] [Nonempty Q] : JointEstimates Q
  pairing [InterpolationSystem] [NegligiblePermutation] [Digit] (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)] :
    IntegralVariation F

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
