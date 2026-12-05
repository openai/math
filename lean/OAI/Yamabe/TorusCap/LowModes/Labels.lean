module

public import OAI.Yamabe.Monopole.CharacterIdentities
public import OAI.Yamabe.TorusCap.Chambers.Basic

namespace OAI

/-!
# Index sets of soft adjoint modes

`axes t` consists of the resonant root and Cartan coordinates at `t`.
For each `i ∈ t.roots` the two root coordinates are ordered `upperAxis`
and `lowerAxis` according to the Borel pointing into the alcove.
-/

public noncomputable section

namespace Yamabe.TorusCap.LowModes
open Yamabe.Monopole Chambers

/-- Coordinates of the complexified adjoint fixed subspace. -/
def axes (t : TorusAngles) : Finset Axis := by
  classical
  exact Finset.univ.filter fun a => a.char t.diag = 1

theorem mem_axes {a : Axis} {t : TorusAngles} : a ∈ axes t ↔ a.char t.diag = 1 := by
  classical
  simp [axes]

theorem mem_axes_eval {a : Axis} {t : TorusAngles} : a ∈ axes t ↔ ∃ n : ℤ, a.eval t = n := by
  rw [mem_axes, Axis.char_diag, turns_exp_eq_one]

/-- Retained resonant root. -/
@[expose] def upperAxis (t : TorusAngles) (i : Fin 3) : Axis :=
  .inl (i, if upper t i then 1 else 2)

/-- Discarded resonant root. -/
@[expose] def lowerAxis (t : TorusAngles) (i : Fin 3) : Axis :=
  .inl (i, if upper t i then 2 else 1)

theorem lowerAxis_injective (t : TorusAngles) : Function.Injective (lowerAxis t) := by
  intro i j hij
  exact (Prod.mk.inj (Sum.inl.inj hij)).1

theorem upperAxis_injective (t : TorusAngles) : Function.Injective (upperAxis t) := by
  intro i j hij
  exact (Prod.mk.inj (Sum.inl.inj hij)).1

theorem flip_lowerAxis (t : TorusAngles) (i : Fin 3) : (lowerAxis t i).flip = upperAxis t i := by
  unfold lowerAxis upperAxis; split <;> rfl

theorem flip_upperAxis (t : TorusAngles) (i : Fin 3) : (upperAxis t i).flip = lowerAxis t i := by
  rw [← flip_lowerAxis, Axis.flip_flip]

theorem lowerAxis_mem {t : TorusAngles} {i : Fin 3} : lowerAxis t i ∈ axes t ↔ i ∈ t.roots := by
  rw [mem_axes, lowerAxis, Axis.char_diag_inl_eq_one]
  split <;> simp

theorem upperAxis_mem {t : TorusAngles} {i : Fin 3} : upperAxis t i ∈ axes t ↔ i ∈ t.roots := by
  rw [mem_axes, upperAxis, Axis.char_diag_inl_eq_one]
  split <;> simp

/-- The discarded adjoint coordinates. -/
def lows (t : TorusAngles) : Finset Axis := t.roots.image (lowerAxis t)

theorem mem_lows {t : TorusAngles} {a : Axis} :
    a ∈ lows t ↔ ∃ i ∈ t.roots, lowerAxis t i = a := Finset.mem_image

theorem lows_subset_axes (t : TorusAngles) : lows t ⊆ axes t := by
  intro a h
  rcases mem_lows.mp h with ⟨_,hi,rfl⟩
  exact lowerAxis_mem.mpr hi

end Yamabe.TorusCap.LowModes

end

end OAI
