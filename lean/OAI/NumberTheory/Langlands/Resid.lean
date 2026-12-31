module

public import OAI.NumberTheory.Langlands.BTDefs
public import OAI.NumberTheory.Langlands.ScoreLaw

/-!
# Residue images and logarithms

Paper 4, prefixes (§rates:tangent). A form of logarithm in a BT lattice at o,
presented together with the *image on residue*. The latter sends a sublattice to
a cut, preserving sums; rank captures the atom of zero displacement.
Hence each lattice gives a score ("logarithm") measured by these cuts.

Typically o is a form, and the lattice is obtained from formal bundles. Then the
image will be the image of the corresponding map on residue. Here we isolate the
structures we need for the tangent law: a BT lattice X, and a target ranked cut
lattice R. No tensor data needed.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

variable {X : Type*} [Lattice X] [Ranked X] [BT X]

/-- Residue image data defining logarithms at o. -/
structure Resid (o : X) (R : Type*) [CompleteLattice R] [Ranked R] where
  /-- Image of sublattices in residue -/
  image : Set.Iic o → R
  image_sup (u v) : image (u ⊔ v) = image u ⊔ image v
  /-- Score on residue -/
  log : X → Score2 R
  ge_log (x : X) (s : ℝ) : (log x).ge s = image ⟨o ⊓ shift x (-s), inf_le_left⟩
  rk_log (x : X) (s : ℝ) : rk ((log x).ge s) = (displacement o x).real (Set.Ici s)

namespace Resid

variable {o : X} {R : Type*} [CompleteLattice R] [Ranked R] (D : Resid o R)

theorem mono_image : Monotone D.image := by
  intro u v h
  exact sup_eq_right.mp (by rw [← D.image_sup, sup_eq_right.mpr h])

theorem mono_log : Monotone D.log := by
  intro x y h s
  rw [D.ge_log, D.ge_log]
  exact D.mono_image (inf_le_inf le_rfl (shift_mono h le_rfl))

theorem image_eq (u : Set.Iic o) : D.image u = (D.log u).ge 0 := by
  rw [D.ge_log]
  exact congrArg _ (Subtype.ext (by simp [inf_eq_right.mpr u.property]))

theorem ge_log_shift (x : X) (t s : ℝ) : (D.log (shift x t)).ge s = (D.log x).ge (s - t) := by
  rw [D.ge_log, D.ge_log]
  exact congrArg _ (Subtype.ext (by simp [sub_eq_add_neg]))

end Resid
end OAI.NumberTheory.Langlands
