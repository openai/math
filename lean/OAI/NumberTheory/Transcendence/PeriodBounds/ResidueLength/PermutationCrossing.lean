module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.Crossing
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.CyclicPaths
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.PermutationTrace

/-!
# Crossings from controlled permutations and temperature rectangle
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Crossing

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT

variable {ι : Type} {m : ValuedScale ι} {W : Safe m → Type 1}
  [Wires W] [∀ X, MetricSpace (W X)]

structure CrossingCriterion (tile : (X : Safe m) → ℝ → ℝ → W X) : Prop where
  rect {X : Safe m} (hx : X.Warm)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    dist (tile X a b) (tile X c d) ^ 2 =
      ((a-c)^2 + (b-d)^2) * (X.rate / 2)
  ctrl {X : Safe m} (hx : X.Warm) (f : ∀ i, X i → Equiv.Perm (X i)) :
    Controlled (tile X) (change f)

variable {tile : (X : Safe m) → ℝ → ℝ → W X} (L : CrossingCriterion tile)
include L

theorem CrossingCriterion.route {X : Safe m} (hx : X.Warm)
    (f : ∀ i, X i → Equiv.Perm (X i)) (hf : ∀ i, LatinSquare (f i)) :
    Route (tile X) (change f) (X.rate / 2) where
  sq := L.rect hx
  control := L.ctrl hx f
  triangle := by
    -- as Broadcast.common
    let g (i) (p : X i) := Equiv.ofBijective _ (hf i p)
    let h (i) (y : X i) : X i ≃ X i := {
      toFun x := (f i x).symm y
      invFun p := (g i p).symm y
      left_inv x := (Equiv.symm_apply_eq _).mpr ((f i x).apply_symm_apply y).symm
      right_inv p := (Equiv.symm_apply_eq _).mpr ((g i p).apply_symm_apply y).symm
    }
    refine ⟨_, _, L.ctrl hx g, L.ctrl hx h, ?_⟩
    hatch!
    rintro i ⟨x,p⟩
    exact Prod.ext rfl ((f i x).symm_apply_apply p)

theorem CrossingCriterion.paths [IsometricGates W] [Nice W] [∀ X, Space (W X)] :
    Paths tile where
  highPath hx f hf _ _ _ hab hbc := (L.route hx f hf).stroke_high hab hbc
  lowPath hx f hf _ _ _ hac hcd := (L.route hx f hf).stroke_low hac hcd
  plus := latin_add
  minus := latin_sub
  simultaneous _ _ _ _ := by simp
  products := Stroke.duet

end OAI.NumberTheory.Transcendence.PeriodBounds.Crossing
