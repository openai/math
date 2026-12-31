module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Transport.Control
public import OAI.NumberTheory.Langlands.Tower.Move
import OAI.NumberTheory.Langlands.Param.Generates

/-!
# Obtaining substitutions
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Transport

theorem moves [Tower.MoveAPI] (p : ℕ) [Fact p.Prime] : HasMoves p := by
  intro K s z hz
  let f : K →ₐ[ℚ_[p]] Cp p := (IsScalarTower.toAlgHom _ (QpBar p) _).comp K.field.val
  have norm_t : ‖s.t‖ = ‖s.π‖ := by rw [← Tilt.norm_sharp, s.eq, K.norm_inc]
  have norm (x : K) : ‖f x‖ = ‖x‖ := K.norm_inc _
  have ht : 0 < ‖s.t‖ := by rw [norm_t]; exact norm_pos_iff.mpr s.unif.ne_zero
  have lt : ‖s.t‖ < 1 := by rw [norm_t]; exact s.unif.norm_lt_one
  have gen : Param.Generates s.t := by
    have : FiniteDimensional ℚ_[p] f.fieldRange :=
      (AlgEquiv.ofInjectiveField f).toLinearEquiv.finiteDimensional
    apply Param.generates_uniformizer p _ f.fieldRange ⟨s.π, s.eq.symm⟩
    · rwa [Tilt.norm_sharp]
    rintro _ ⟨x, rfl⟩
    change ‖f x‖ < 1 → ‖f x‖ ≤ ‖s.t.sharp‖
    rw [norm, Tilt.norm_sharp, norm_t, ← Ram.depth_le_depth ℚ_[p],
      LExt.depth_iff.mp (K.depth_unif s.unif), LExt.ht, Ram.height_one, Ram.inv_ramIndex_le_depth]
    exact id
  obtain ⟨j, n, m, e⟩ := Tower.MoveAPI.substitute ht lt gen hz
  exact ⟨j, ⟨n, m⟩, e⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Transport
