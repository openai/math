module

public import OAI.NumberTheory.Langlands.FieldMotionGroups

/-!
# Arcs between field motion groups

For transport along embeddings of number fields. A conjugating element is
specified so that the induced maps are strictly functorial.
-/

public noncomputable section

open Topology

namespace OAI.NumberTheory.Langlands

variable {F E L : Type} [Field F] [Field E] [Field L]

/-- A field extension with a specified transport between chosen positions
over ℚ. -/
@[ext] structure MotionArc (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
    (ι : ClosureHom ℚ F) (ι' : ClosureHom ℚ E) where
  f : ClosureHom F E
  k : K
  eq : (f.comp ι).comp (.auto (GalCompact.gal K k)) = ι'

namespace MotionArc

open Langlands

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {ι : ClosureHom ℚ F} {ι' : ClosureHom ℚ E} {ι'' : ClosureHom ℚ L}
  (a : MotionArc K ι ι')

theorem exists_arc (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
    (ι : ClosureHom ℚ F) (ι' : ClosureHom ℚ E) (f : ClosureHom F E) :
    ∃ a : MotionArc K ι ι', a.f = f := by
  obtain ⟨σ, hσ⟩ := ClosureHom.exists_auto (f.comp ι) ι' (Subsingleton.elim ..)
  obtain ⟨k, rfl⟩ := GalCompact.gal_surjective K σ
  exact ⟨⟨f, k, hσ⟩, rfl⟩

@[expose] section

variable (K) in
/-- Strict inclusion as arc. -/
@[simps] def incl (f : ClosureHom F E) (h : f.comp ι = ι') : MotionArc K ι ι' :=
  ⟨f, 1, by rw [map_one, ClosureHom.auto_one, ClosureHom.comp_id, h]⟩

variable (K ι) in
/-- Identity arc. -/
@[simps!] def id : MotionArc K ι ι := incl K (.id F) rfl

/-- Composition of arcs. -/
@[simps] def comp (b : MotionArc K ι' ι'') (a : MotionArc K ι ι') : MotionArc K ι ι'' :=
  ⟨b.f.comp a.f, a.k * b.k, by
    rw [map_mul, ClosureHom.auto_mul, ← ClosureHom.comp_assoc,
      ClosureHom.comp_assoc b.f, ClosureHom.comp_assoc b.f, a.eq, b.eq]⟩

end

@[simp] lemma id_comp : (id K ι').comp a = a :=
  MotionArc.ext rfl (mul_one _)

@[simp] lemma comp_id : a.comp (id K ι) = a :=
  MotionArc.ext rfl (one_mul _)

lemma comp_assoc {M : Type} [Field M] {ι''' : ClosureHom ℚ M}
    (c : MotionArc K ι'' ι''') (b : MotionArc K ι' ι'') (a : MotionArc K ι ι') :
    (c.comp b).comp a = c.comp (b.comp a) :=
  MotionArc.ext rfl (mul_assoc _ _ _).symm

lemma gal_conjugate (σ : AbsGal E) :
    ι.galMap (a.f.galMap σ) =
      GalCompact.gal K a.k * ι'.galMap σ * (GalCompact.gal K a.k)⁻¹ := by
  have h := congrArg (fun g => g.galMap σ) a.eq
  rw [← h, ClosureHom.comp_galMap_apply, ClosureHom.comp_galMap_apply,
    ClosureHom.auto_galMap_apply]
  group

variable [NumberField F] [NumberField E]

lemma conjugate_mem (k : KF K ι') : a.k * k * a.k⁻¹ ∈ KF K ι := by
  rw [mem_KF, map_mul, map_mul, map_inv]
  exact ⟨a.f.galMap (KF.gal K ι' k), by rw [gal_conjugate, KF.galMap_gal]⟩

/-- Map between compact field groups. -/
def mapK : KF K ι' →ₜ* KF K ι :=
  let ad : K →ₜ* K := ⟨(MulAut.conj a.k).toMonoidHom,
    (continuous_const.mul continuous_id').mul continuous_const⟩
  (ad.comp (KF.subtype K ι')).codRestrict _ a.conjugate_mem

@[simp] theorem coe_mapK (k : KF K ι') : (a.mapK k : K) = a.k * k * a.k⁻¹ := by rfl

/-- Map between field motion groups. -/
@[expose] def map : ZF K ι' →ₜ* ZF K ι := TimeGroup.map a.mapK

@[simp] lemma map_fst (z) : (a.map z).1 = z.1 := rfl
@[simp] lemma map_snd (z) : (a.map z).2 = a.mapK z.2 := rfl
@[simp] lemma map_mk (t k) : a.map (t, k) = (t, a.mapK k) := rfl

lemma subtype_map (z : ZF K ι') :
    ZF.subtype K ι (a.map z) = (1, a.k) * ZF.subtype K ι' z * (1, a.k)⁻¹ := by
  exact Prod.ext (by simp) rfl

theorem gal_mapK (k : KF K ι') :
    KF.gal K ι (a.mapK k) = a.f.galMap (KF.gal K ι' k) := by
  apply ι.injective_galMap ι.finite
  rw [KF.galMap_gal, coe_mapK, map_mul, map_mul, map_inv, gal_conjugate, KF.galMap_gal]

theorem gal_map (z : ZF K ι') :
    ZF.gal K ι (a.map z) = a.f.galMap (ZF.gal K ι' z) :=
  a.gal_mapK z.2

theorem mapK_isOpenEmbedding : IsOpenEmbedding a.mapK :=
  (KF K ι).isOpen.isOpenEmbedding_subtypeVal.of_comp _ <|
    ((Homeomorph.mulLeft a.k).trans (Homeomorph.mulRight a.k⁻¹)).isOpenEmbedding.comp
      (KF K ι').isOpen.isOpenEmbedding_subtypeVal

theorem map_isOpenEmbedding : IsOpenEmbedding a.map :=
  IsOpenEmbedding.id.prodMap a.mapK_isOpenEmbedding

theorem mapK_injective : Function.Injective a.mapK := a.mapK_isOpenEmbedding.injective

theorem map_injective : Function.Injective a.map := a.map_isOpenEmbedding.injective

instance mapK_finiteIndex : a.mapK.toMonoidHom.range.FiniteIndex :=
  let S : OpenSubgroup (KF K ι) := ⟨a.mapK.toMonoidHom.range,
    a.mapK_isOpenEmbedding.isOpen_range⟩
  OpenSubgroup.finiteIndex S

instance map_finiteIndex : a.map.toMonoidHom.range.FiniteIndex :=
  TimeGroup.finiteIndex_map a.mapK

variable (K ι) in
@[simp] lemma id_mapK : (id K ι).mapK = .id _ := by
  ext k
  simp

variable (K ι) in
@[simp] lemma id_map : (id K ι).map = .id _ := by
  unfold map
  rw [id_mapK]
  rfl

lemma comp_mapK [NumberField L] (b : MotionArc K ι' ι'') (a : MotionArc K ι ι') :
    (b.comp a).mapK = a.mapK.comp b.mapK := by
  ext k
  simp [mul_assoc]

lemma comp_map [NumberField L] (b : MotionArc K ι' ι'') (a : MotionArc K ι ι') :
    (b.comp a).map = a.map.comp b.map := by
  unfold map
  rw [comp_mapK]
  rfl

end MotionArc

end OAI.NumberTheory.Langlands
