module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rotation

/-!
# Rotation as equivalence
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.MarkCH

open AG

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} {σ : Equiv.Perm E} [Finite E]
    [BM (Space k)] {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : J p k n σ →* Module.End ℂ W)
    {s t : List (Step n E)} (u v : List (Step n E))

/-- Rotation, allowing a proof of word shape rather than needing
the words in definitional normal form. No scalar normalization. -/
def rotation (_es : s = u++v) (_et : t = v.map (Step.map σ) ++ u) :
    MarkCH ρ s ≃ₗ[ℂ] MarkCH ρ t := by
  subst s; subst t
  exact .ofBijective (rotate ρ u v) (rotate_bijective ..)

variable (es : s = u++v) (et : t = v.map (Step.map σ) ++ u)
lemma rotation_toLinearMap :
    (rotation ρ u v es et).toLinearMap =
      transfer ρ et.symm ∘ₗ rotate ρ u v ∘ₗ transfer ρ es := by
  subst s; subst t; rfl

lemma rotation_mem (i : ℤ) (x) :
    rotation ρ u v es et x ∈ grade ρ t i ↔ x ∈ grade ρ s i := by
  subst s; subst t
  exact rotate_mem ρ i x

end OAI.NumberTheory.Langlands.LatticeModifications.MarkCH
