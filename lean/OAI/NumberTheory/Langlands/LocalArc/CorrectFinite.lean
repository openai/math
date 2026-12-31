module

public import OAI.NumberTheory.Langlands.MoveFinite
import OAI.NumberTheory.Langlands.LocalArc.Correct

/-!
# Strict compatibility at finite places
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace LocalArc

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [FullLocal K] [FullLocalBasic K] [FullLocalMoveFinite K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {E : Type} [Field E] [NumberField E] {ι' : ClosureHom ℚ E}
  {v : FinPlace F} {P : Prolong K ι v}
  {w : FinPlace E} {Q : Prolong K ι' w}

/-- The conjugator can be corrected to give strict compatibility (including
the SU(2) factor). The induced map on the W-tilde part remains unchanged. -/
theorem exists_strictFinite (b : LocalArc P Q) :
    ∃ b' : LocalArc P Q, b'.StrictFinite ∧
      b'.a.f = b.a.f ∧ b'.g = b.g ∧ b'.mapW = b.mapW := by
  obtain ⟨c, hc⟩ := b.movesFinite.inner
  have h1 : ZF.gal K ι (P.locSU c⁻¹) = 1 := by
    simp [P.locSU_apply, P.gal_locFin]
  obtain ⟨b', hf, hg, -, h⟩ := b.exists_corrected (P.locSU c⁻¹) (P.locFin_mem _) h1
  refine ⟨b', ?_, hf, hg, ?_⟩
  · intro u
    rw [h, hc]
    simp [mul_assoc]
  · ext x
    apply P.locW_injective
    rw [locW_mapW, h, ← locW_mapW, P.locSU_apply, P.locW_apply, ← map_inv,
      ← map_mul, ← map_mul]
    congr 1
    simp

end LocalArc
end OAI.NumberTheory.Langlands
