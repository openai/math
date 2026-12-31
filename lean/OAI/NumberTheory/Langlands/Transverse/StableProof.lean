module

public import OAI.NumberTheory.Langlands.Transverse.StableScope
public import OAI.NumberTheory.Langlands.StableWire
public import OAI.NumberTheory.Langlands.Transverse.SawTable
public import OAI.NumberTheory.Langlands.TransverseWire

/-!
# Stable simultaneous consequence
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Transverse

open scoped Ac

variable {C : Ac.{0}} [Tensor C] {r : C → ℝ} {P : PP C}

open Filter

theorem Request.eventually {p : C → Prop} (hp : Request r p) (h : UniversalTransverse r) :
    ∀ᶠ W in batteryFilter r, p W := by
  cases hp with
  | iso j hm hu hv he =>
    exact (h.compresses hm).iso hu hv he
  | complement j hm hu p hp =>
    have a := h.compresses hm
    exact (a.epi hu hp).and (a.iso_some (hu.of_epi hp))

theorem Strong.stableScope [Abel C] [Measured C] [TensorMeasured C]
    (h : Strong (len C)) (ht : Tails (len C)) : StableScope (len C) := by
  intro I _ p hp
  have hm : ∀ X Y : C, len C (X ⊗ₒ Y) = len C X * len C Y := by simp
  have hu : len C (tUnit C) = 1 := by simp
  have := batteryFilter.countable hu hm ht.fits_all
  have := batteryFilter.neBot hu hm
  have all : ∀ᶠ W in batteryFilter (len C), ∀ i, p i W :=
    eventually_countable_forall.mpr fun i => (hp i).eventually h.universal
  exact ((batteryFilter.mass _).and all).exists

end OAI.NumberTheory.Langlands.Transverse
