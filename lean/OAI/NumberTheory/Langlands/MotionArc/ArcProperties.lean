module

public import OAI.NumberTheory.Langlands.MotionArc.Arc

/-! Image and comparison of maps along arcs. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.MotionArc

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  {ι : ClosureHom ℚ F} {ι' : ClosureHom ℚ E}
  (a b : MotionArc K ι ι')

theorem mem_range_mapK (k : KF K ι) :
    k ∈ Set.range a.mapK ↔ KF.gal K ι k ∈ Set.range a.f.galMap := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨_, (a.gal_mapK k).symm⟩
  · rintro ⟨σ, hσ⟩
    have hk : a.k⁻¹ * k * a.k ∈ KF K ι' := by
      rw [mem_KF, map_mul, map_mul, map_inv, ← KF.galMap_gal, ← hσ, gal_conjugate]
      exact ⟨σ, by group⟩
    refine ⟨⟨_, hk⟩, Subtype.ext ?_⟩
    rw [coe_mapK, Subtype.coe_mk]
    group

theorem mem_range_map (z : ZF K ι) :
    z ∈ Set.range a.map ↔ ZF.gal K ι z ∈ Set.range a.f.galMap := by
  rcases z with ⟨t, k⟩
  constructor
  · rintro ⟨z, h⟩
    exact ⟨_, h ▸ (a.gal_map z).symm⟩
  · intro hz
    obtain ⟨k, rfl⟩ := (a.mem_range_mapK k).mpr hz
    exact ⟨(t, k), rfl⟩

omit [NumberField F] [NumberField E] in
theorem gal_ratio (σ : AbsGal F) (h : b.f.comp (.auto σ) = a.f) :
    GalCompact.gal K (b.k * a.k⁻¹) = ι.galMap σ := by
  rw [map_mul, map_inv]
  apply (mul_inv_eq_iff_eq_mul).mpr
  apply ClosureHom.auto_injective
  apply (b.f.comp ι).comp_left_cancel
  rw [b.eq, ClosureHom.auto_mul, ← ClosureHom.comp_assoc _ (ClosureHom.auto _),
    ClosureHom.comp_assoc b.f ι (ClosureHom.auto _),
    ← ClosureHom.auto_comp, ← ClosureHom.comp_assoc b.f, h, a.eq]

omit [NumberField E] in
theorem ratio_mem (h : a.f.base = b.f.base) : b.k * a.k⁻¹ ∈ KF K ι := by
  obtain ⟨σ, hσ⟩ := ClosureHom.exists_auto _ _ h.symm
  exact (mem_KF ..).mpr ⟨σ, (a.gal_ratio b σ hσ).symm⟩

/-- Conjugator carrying the map for `a` to that for `b`. -/
@[expose] def ratio (h : a.f.base = b.f.base) : KF K ι :=
  ⟨_, a.ratio_mem b h⟩

variable (h : a.f.base = b.f.base)

omit [NumberField E] in
@[simp] theorem coe_ratio : (a.ratio b h : K) = b.k * a.k⁻¹ := rfl

theorem ratio_mapK (k : KF K ι') :
    a.ratio b h * a.mapK k * (a.ratio b h)⁻¹ = b.mapK k := by
  ext
  simp
  group

theorem ratio_map (z : ZF K ι') :
    (1, a.ratio b h) * a.map z * (1, a.ratio b h)⁻¹ = b.map z :=
  Prod.ext (by simp) (a.ratio_mapK b h _)

omit [NumberField E] in
theorem ratio_auto :
    b.f.comp (.auto (KF.gal K ι (a.ratio b h))) = a.f := by
  obtain ⟨σ, hσ⟩ := ClosureHom.exists_auto _ _ h.symm
  have : KF.gal K ι (a.ratio b h) = σ := by
    apply ι.injective_galMap ι.finite
    rw [KF.galMap_gal, coe_ratio, a.gal_ratio b σ hσ]
  rwa [this]

end OAI.NumberTheory.Langlands.MotionArc
