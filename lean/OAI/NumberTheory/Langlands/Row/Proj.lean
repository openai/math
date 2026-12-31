module

public import OAI.NumberTheory.Langlands.SeamVolume

/-!
# Utilities for split row quotients
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Row.Proj
open scoped Ac

variable {C : Ac} [Tensor C] [Rows C] {A B : Row C}

/-- Any split quotient becomes a coordinate projection after padding by
a dummy source. -/
theorem exists_pad (f : A.Proj B) :
    ∃ e : f.same.sum.Iso f.same.sum, e.hom ≫ₐ bip.snd = bip.fst ≫ₐ f.hom := by
  obtain ⟨g, hg⟩ := f.split
  refine ⟨⟨(bip.swap ..).trans ((bip.shear (-g)).trans
    ((bip.swap ..).trans (bip.shear f.hom))), .rfl⟩, ?_⟩
  change ((bip.swap ..).hom ≫ₐ (bip.shear (-g)).hom ≫ₐ
    (bip.swap ..).hom ≫ₐ (bip.shear f.hom).hom) ≫ₐ _ = _
  simp [Mor.seq_add, bip.shear_hom_snd_seq, bip.swap, hg]

end OAI.NumberTheory.Langlands.Row.Proj
