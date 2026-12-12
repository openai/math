module

public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Defs
import OAI.NumberTheory.Transcendence.Fields.Automorphism

/-!
# Packets of complex embeddings

Following *Arithmetic estimates* (§§5, 10; H). We use actual embeddings to
measure packet mass and work also with lifts to automorphisms. Every packet
embedding has such a lift, and we admit **all** such lifts.

Compare prior `IteratedPeriods.PacketBatch` (returns, heights, law mass, also using
automorphisms). Here: just finite-embedding packets with ordinary fraction
lower bound; rate control (see `Branch`) allowing larger heights; no condition
on the untransformed center; end conclusions for a prescribed ultrafilter.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

/-- A family of nonempty packets over one data field,
of embedding mass at least `δ`. -/
structure Leaf (I : Type) where
  D : IntermediateField ℚ ℂ
  [fd : FiniteDimensional ℚ D]
  P : I → Set (D →+* ℂ)
  δ : ℝ
  pos : 0 < δ
  mass (i : I) : δ ≤ (P i).ncard / (Module.finrank ℚ D : ℝ)

namespace Leaf

attribute [instance] fd

variable {I : Type} (L : Leaf I)

def Has (i : I) (σ : ℂ ≃+* ℂ) : Prop :=
  σ.toRingHom.comp L.D.val.toRingHom ∈ L.P i

theorem nonempty (i : I) : (L.P i).Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  intro h
  have ht := lt_of_lt_of_le L.pos (L.mass i)
  simp [h] at ht

theorem realization (D : IntermediateField ℚ ℂ) [Algebra.IsAlgebraic ℚ D]
    (τ : D →+* ℂ) : ∃ σ : ℂ ≃+* ℂ, σ.toRingHom.comp D.val.toRingHom = τ := by
  obtain ⟨σ, hσ⟩ := Fields.exists_extend τ.toRatAlgHom
    (.inl (Eq.trans_lt (trdeg_eq_zero (R := ℚ) (A := D)) Cardinal.aleph0_pos))
  exact ⟨σ.toRingEquiv, RingHom.ext hσ⟩

theorem exists_has (i : I) : ∃ σ, L.Has i σ := by
  obtain ⟨τ, hτ⟩ := L.nonempty i
  obtain ⟨σ, rfl⟩ := realization L.D τ
  exact ⟨σ, hτ⟩

end Leaf

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
