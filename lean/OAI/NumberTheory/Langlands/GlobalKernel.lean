module

public import OAI.NumberTheory.Langlands.GlobalBasic
public import OAI.NumberTheory.Langlands.GaloisLevel

public import OAI.NumberTheory.Langlands.RingHom.Explicit

import OAI.NumberTheory.Langlands.MotionArc.ArcProperties
import OAI.NumberTheory.Langlands.ClosureHom.Factor
import OAI.NumberTheory.Langlands.ClosureHom.Correspondence

/-!
# Relative kernels

With `W` global Weil over ℚ, the relative kernel at `F` is the closed
commutator subgroup of `W_F`, i.e., the kernel of `cl_F`.
Every neighborhood of 1 contains such a kernel for a Galois `F`.

In particular, in the terminology of paper 6, one automatically has
a relative Weil representation when considering arbitrary continuous
homomorphisms from a global Weil group to a Lie group.
-/

public section
noncomputable section

open Topology

namespace OAI.NumberTheory.Langlands

open GroupTheory.Langlands Langlands

structure GalLevel extends NFLevel ℚ where
  gal : IsGalois ℚ toNFLevel.K

attribute [instance] GalLevel.gal

namespace GalLevel

instance : Inhabited GalLevel := ⟨⟨(ClosureHom.id ℚ).level, inferInstanceAs (IsGalois ℚ ℚ)⟩⟩

/-- Galois levels over ℚ refine any neighborhood of `1`. -/
theorem cofinal {S : Set (AbsGal ℚ)} (hS : S ∈ 𝓝 1) :
    ∃ i : GalLevel, (i.emb.range : Set (AbsGal ℚ)) ⊆ S := by
  obtain ⟨m, hm, h⟩ := NFLevel.exists_normal_level hS
  rw [m.emb.normal_range_iff m.emb.finite, Subsingleton.elim m.emb.base (algebraMap ℚ m.K),
    RingHom.isGalois_algebraMap] at hm
  exact ⟨⟨m,hm⟩, h⟩

theorem refine (i j : NFLevel ℚ) :
    ∃ k : GalLevel, k.emb.range ≤ i.emb.range ∧ k.emb.range ≤ j.emb.range := by
  obtain ⟨k, h⟩ := cofinal (i.eventually_range.and j.eventually_range)
  exact ⟨k, fun _ hx => (h hx).1, fun _ hx => (h hx).2⟩

end GalLevel

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    {P : ClassFamily K} (ι : ClosureHom ℚ F)

/-- Relative kernel in the absolute group. -/
@[expose] def ClassFamily.kerAt (P : ClassFamily K) : Subgroup (TimeGroup K) :=
  (P.cl ι).toMonoidHom.ker.map (ZF.subtype K ι).toMonoidHom

theorem IsWeilBase.kerAt_compact (h : IsWeilBase P) :
    IsCompact (P.kerAt ι : Set (TimeGroup K)) := by
  have hc : IsClosed ((P.cl ι).toMonoidHom.ker : Set (ZF K ι)) := by
    rw [(h.isTopAb ι).ker]
    exact Subgroup.isClosed_topologicalClosure _
  suffices IsCompact ((P.cl ι).toMonoidHom.ker : Set (ZF K ι)) from
    this.image (ZF.subtype K ι).continuous
  refine (isProperMap_fst_of_compactSpace.isCompact_preimage
    (isCompact_singleton (x := (1 : Multiplicative ℝ)))).of_isClosed_subset hc ?_
  intro x hx
  change P.cl ι x = 1 at hx
  change x.1 = _
  rw [← h.time_cl, hx, map_one]

variable {ι}

theorem IsWeilBase.kerAt_mono (h : IsWeilBase P) {ι' : ClosureHom ℚ E}
    (le : ι'.range ≤ ι.range) : P.kerAt ι' ≤ P.kerAt ι := by
  obtain ⟨f, hf⟩ := ι.exists_factor ι.finite _ le
  let a := MotionArc.incl K f hf
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨a.map x, ?_, ?_⟩
  · change P.cl ι' x = 1 at hx
    change P.cl ι (a.map x) = 1
    rw [h.cl_map, hx, map_one]
  · change ZF.subtype _ _ _ = ZF.subtype _ _ _
    rw [a.subtype_map, show ((1, a.k) : TimeGroup K) = 1 from rfl]
    simp

theorem IsWeilBase.kerAt_small (h : IsWeilBase P)
    {S : Set (TimeGroup K)} (hs : S ∈ 𝓝 1) :
    ∃ k : GalLevel, (P.kerAt k.emb : Set (TimeGroup K)) ⊆ S := by
  obtain ⟨V, hv, ho, h1⟩ := mem_nhds_iff.mp hs
  by_contra! hh
  let t (i : GalLevel) : Set (TimeGroup K) := P.kerAt i.emb \ V
  have hc (i) : IsCompact (t i) := (h.kerAt_compact _).diff ho
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t
    (fun i j => by
      obtain ⟨k, hk, hk'⟩ := GalLevel.refine i.toNFLevel j.toNFLevel
      exact ⟨k, Set.sdiff_subset_sdiff_left (h.kerAt_mono hk),
        Set.sdiff_subset_sdiff_left (h.kerAt_mono hk')⟩)
    (fun i => Set.sdiff_nonempty.mpr fun e => hh i (e.trans hv))
    hc (fun i => (hc i).isClosed)
  rw [Set.mem_iInter] at hx
  have : x = 1 := h.separates x (fun _ _ _ _ ι => by
    obtain ⟨y, hy, e⟩ := (hx ⟨ι.level, inferInstance⟩).1
    exact ⟨y, e, hy⟩)
  exact (hx default).2 (this.symm ▸ h1)

/-- Local lemma for normality of relative kernels. -/
theorem mapped_commutator_closure_normal {G H : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (f : H →ₜ* G) (hf : IsEmbedding f) (hn : f.toMonoidHom.range.Normal) :
    ((commutator H).topologicalClosure.map f.toMonoidHom).Normal := by
  rw [← (TopAb.isTopAb_mk H).ker]
  constructor
  rintro _ ⟨x, hx, rfl⟩ y
  let e : G →ₜ* G :=
    ⟨(MulAut.conj y).toMonoidHom,
      (continuous_const.mul continuous_id').mul continuous_const⟩
  let g := ContinuousMonoidHom.liftAlong f (e.comp f) hf (by
    rintro _ ⟨t, rfl⟩
    exact hn.conj_mem _ ⟨_, rfl⟩ y)
  have : f (g x) = y * f x * y⁻¹ := ContinuousMonoidHom.liftAlong_apply ..
  refine ⟨g x, ?_, this⟩
  change TopAb.mk H x = 1 at hx
  change TopAb.mk H (g x) = 1
  rw [← TopAb.map_mk, hx, map_one]

variable {ι' : ClosureHom ℚ E}

/-- Relative kernel in `W_F` for an extension to `E`. -/
@[expose] def MotionArc.relKer (a : MotionArc K ι ι') : Subgroup (ZF K ι) :=
  (commutator (ZF K ι')).topologicalClosure.map a.map.toMonoidHom

theorem MotionArc.relKer_normal (a : MotionArc K ι ι') (ha : a.f.base.IsGalois) :
    a.relKer.Normal := by
  apply mapped_commutator_closure_normal _ a.map_isOpenEmbedding.isEmbedding
  have e : a.map.toMonoidHom.range = a.f.range.comap (ZF.gal K ι).toMonoidHom :=
    Subgroup.ext a.mem_range_map
  rw [e]
  exact ((a.f.normal_range_iff a.f.finite).mpr ha).comap _

theorem MotionArc.relKer_closed (a : MotionArc K ι ι') :
    IsClosed (a.relKer : Set (ZF K ι)) := by
  have h : IsClosedEmbedding a.map :=
    ⟨a.map_isOpenEmbedding.isEmbedding,
      a.map.toMonoidHom.range.isClosed_of_isOpen a.map_isOpenEmbedding.isOpen_range⟩
  exact h.isClosedMap _ (Subgroup.isClosed_topologicalClosure _)

theorem IsWeilBase.relKer_small (h : IsWeilBase P)
    {S : Set (ZF K ι)} (hs : S ∈ 𝓝 1) :
    ∃ (j : GalLevel) (a : MotionArc K ι j.emb), a.f.base.IsGalois ∧
      (a.relKer : Set (ZF K ι)) ⊆ S := by
  have hS := (ZF.subtype_isOpenEmbedding K ι).isOpenMap.image_mem_nhds hs
  rw [map_one] at hS
  obtain ⟨i, hi⟩ := h.kerAt_small hS
  obtain ⟨j, hj, hj'⟩ := GalLevel.refine i.toNFLevel ι.level
  obtain ⟨f, hf⟩ := ι.exists_factor ι.finite _ hj'
  let a := MotionArc.incl K f hf
  refine ⟨j, a, ?_, ?_⟩
  · change f.base.IsGalois
    rw [← f.normal_range_iff f.finite]
    have : Function.Injective ι.galMap.toMonoidHom := ι.injective_galMap ι.finite
    apply Subgroup.Normal.of_map_injective this
    rw [← ClosureHom.range_comp, hf, j.emb.normal_range_iff j.emb.finite,
      Subsingleton.elim j.emb.base (algebraMap ℚ j.K), RingHom.isGalois_algebraMap]
    exact j.gal
  · rintro _ ⟨x, hx, rfl⟩
    rw [← (h.isTopAb j.emb).ker] at hx
    have he : ZF.subtype K ι (a.map x) ∈ P.kerAt j.emb := by
      rw [a.subtype_map, show ((1, a.k) : TimeGroup K) = 1 from rfl, one_mul, inv_one, mul_one]
      exact ⟨_, hx, rfl⟩
    obtain ⟨y, hy, e⟩ := hi (h.kerAt_mono hj he)
    rwa [ZF.subtype_injective K ι e] at hy

theorem GlobalWeilLaws.relKer_small [GlobalWeilLaws]
    {S : Set (GW ι)} (hs : S ∈ 𝓝 1) :
    ∃ (j : GalLevel) (a : MotionArc GlobalWeilCompact ι j.emb), a.f.base.IsGalois ∧
      (a.relKer : Set (GW ι)) ⊆ S :=
  model.relKer_small hs

end OAI.NumberTheory.Langlands
