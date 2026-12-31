module

public import OAI.NumberTheory.Langlands.MotionArc.Arc

/-!
# Morphisms over Galois on motion groups

Only the absolute Galois projection needs to be respected: no condition
on time, stabilizers etc. is imposed by `MotionHom`.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands

variable (K L : Type) [Group K] [TopologicalSpace K] [GalCompact K]
    [Group L] [TopologicalSpace L] [GalCompact L]

@[ext] structure MotionHom where
  hom : TimeGroup K →ₜ* TimeGroup L
  gal (x : TimeGroup K) : TimeGroup.gal L (hom x) = TimeGroup.gal K x

theorem ZF.mem_range_subtype_iff {F : Type} [Field F] [NumberField F]
    (ι : ClosureHom ℚ F) (x : TimeGroup K) :
    x ∈ Set.range (ZF.subtype K ι) ↔ TimeGroup.gal K x ∈ Set.range ι.galMap :=
  ⟨by rintro ⟨y, rfl⟩; exact ⟨_, ZF.galMap_gal K ι y⟩,
    fun h => ⟨(x.1, ⟨x.2, (mem_KF K ι _).mpr h⟩), rfl⟩⟩

end OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.MotionHom

variable {K L M : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [Group L] [TopologicalSpace L] [GalCompact L]
    [Group M] [TopologicalSpace M] [GalCompact M]
    {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    (P : MotionHom K L) (ι : ClosureHom ℚ F)

theorem hom_mem_range (x : TimeGroup K) :
    P.hom x ∈ Set.range (ZF.subtype L ι) ↔ x ∈ Set.range (ZF.subtype K ι) := by
  rw [ZF.mem_range_subtype_iff, ZF.mem_range_subtype_iff, P.gal]

/-- Restricted map on field groups. -/
def homF : ZF K ι →ₜ* ZF L ι :=
  ContinuousMonoidHom.liftAlong (ZF.subtype L ι) (P.hom.comp (ZF.subtype K ι))
    (ZF.subtype_isOpenEmbedding L ι).isEmbedding
    (by rintro _ ⟨x, rfl⟩; exact (P.hom_mem_range _ _).mpr ⟨_, rfl⟩)

theorem subtype_homF (x : ZF K ι) :
    ZF.subtype L ι (P.homF ι x) = P.hom (ZF.subtype K ι x) :=
  ContinuousMonoidHom.liftAlong_apply ..

theorem gal_homF (x : ZF K ι) :
    ZF.gal L ι (P.homF ι x) = ZF.gal K ι x := by
  apply ι.injective_galMap ι.finite
  rw [ZF.galMap_gal, ZF.galMap_gal, subtype_homF, P.gal]

theorem homF_surjective (h : Function.Surjective P.hom) : Function.Surjective (P.homF ι) := by
  intro y
  obtain ⟨x, hx⟩ := h (ZF.subtype L ι y)
  obtain ⟨x, rfl⟩ := (P.hom_mem_range _ _).mp ⟨_, hx.symm⟩
  exact ⟨x, ZF.subtype_injective _ _ ((P.subtype_homF ι x).trans hx)⟩

variable (K) in
@[expose] def id : MotionHom K K :=
  ⟨.id _, fun _ => rfl⟩

@[expose] def comp (Q : MotionHom L M) (P : MotionHom K L) : MotionHom K M :=
  ⟨Q.hom.comp P.hom, fun x => (Q.gal _).trans (P.gal x)⟩

@[simp] theorem homF_id (x : ZF K ι) : (id K).homF ι x = x :=
  ZF.subtype_injective _ _ ((id K).subtype_homF ι x)

theorem homF_comp (Q : MotionHom L M) (x : ZF K ι) :
    (Q.comp P).homF ι x = Q.homF ι (P.homF ι x) := by
  apply ZF.subtype_injective
  rw [subtype_homF, subtype_homF, subtype_homF]
  rfl

variable {ι} {ι' : ClosureHom ℚ E} (a : MotionArc K ι ι')

omit [NumberField F] [NumberField E] in
/-- Image arc. -/
@[expose] def arc : MotionArc L ι ι' :=
  { f := a.f
    k := (P.hom (1, a.k)).2
    eq := by
      change (a.f.comp ι).comp (.auto (TimeGroup.gal L (P.hom (1, a.k)))) = _
      rw [P.gal]
      exact a.eq }

theorem homF_map (x : ZF K ι') :
    P.homF ι (a.map x) = (P.arc a).map (P.homF ι' x) := by
  apply ZF.subtype_injective
  rw [subtype_homF, a.subtype_map, (P.arc a).subtype_map, subtype_homF, map_mul,
    map_mul, map_inv]
  exact Prod.ext (by simp) rfl

end OAI.NumberTheory.Langlands.MotionHom
