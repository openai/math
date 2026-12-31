module

public import OAI.NumberTheory.Langlands.LocalArc

/-!
# Correcting a local arc over fixed field maps
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace LocalArc

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {E : Type} [Field E] [NumberField E] {ι' : ClosureHom ℚ E}
  {v : Place F} {P : Prolong K ι v}
  {w : Place E} {Q : Prolong K ι' w}

/-- Postcompose conjugation with an element of the stabilizer over 1.
The local and global closure maps are unchanged. -/
theorem exists_corrected (b : LocalArc P Q) (z : ZF K ι) (hz : z ∈ P.D)
    (h1 : ZF.gal K ι z = 1) :
    ∃ b' : LocalArc P Q, b'.a.f = b.a.f ∧ b'.g = b.g ∧
      b'.a.k = ((z.2 : KF K ι) : K) * b.a.k ∧
      ∀ y, b'.a.map y = z * b.a.map y * z⁻¹ := by
  have hgal : GalCompact.gal K z.2 = 1 := by
    rw [← KF.galMap_gal]
    change ι.galMap (ZF.gal K ι z) = 1
    rw [h1, map_one]
  have hmem : (z.2 : K) ∈ PlacePt.transport P.pt P.pt :=
    PlacePt.mem_transport (ZF.subtype K ι z) hz
  refine ⟨⟨⟨b.a.f, z.2 * b.a.k, ?_⟩, b.g, b.continuous, b.square,
    PlacePt.mul_mem_transport hmem b.carries⟩, rfl, rfl, rfl, ?_⟩
  · rw [map_mul, hgal, one_mul, b.a.eq]
  · intro y
    apply Prod.ext
    · simp
    · apply Subtype.ext
      simp [mul_assoc]

end LocalArc
end OAI.NumberTheory.Langlands
