module

public import OAI.NumberTheory.Transcendence.Geo.An.TangentManifold

/-!
# Smooth projective cones

For the proof of Chow's theorem we work directly with punctured cones,
as submanifolds of the coordinate space.
-/

@[expose] public section

noncomputable section

open Filter Topology Function

namespace OAI.NumberTheory.Transcendence.Analytic.Chow

variable {ι : Type} [Fintype ι]

local notation "V" => ι → ℂ
local notation "D" => (ι → ℂ) →L[ℂ] ℂ

/-- Punctured cone over a compact complex submanifold in projective space. -/
structure Cone (S : Set V) : Prop where
  manifold : CManifold S
  immersion (x : S) : HolImmersionAt Subtype.val x
  ne_zero (x : S) : x.val ≠ 0
  smul_mem (x : S) (a : ℂ) (ha : a ≠ 0) : a • x.val ∈ S
  cocompact : ∃ K : Set S, IsCompact K ∧
    ∀ x : S, ∃ y ∈ K, ∃ a : ℂ, a ≠ 0 ∧ x.val = a • y.val

variable {S T : Set (ι → ℂ)} {L : (ι → ℂ) →L[ℂ] ℂ}

def tangent (x : S) : Submodule ℂ V :=
  LinearMap.range (derHol Subtype.val x)

theorem Cone.curve (h : Cone S) (x : S) {w : V} (hw : w ∈ tangent x) :
    ∃ c : ℂ → S, c 0 = x ∧ HolAt c 0 ∧ HasDerivAt (fun t ↦ (c t).val) w 0 := by
  have := h.manifold
  obtain ⟨d, rfl⟩ := hw
  obtain ⟨c, e, hc, rfl⟩ := Tg.exists_holVelocity d 0
  refine ⟨c, e, hc, ?_⟩
  rw [derHol_holVelocity' regAt_subtype_val hc]
  exact (regAt_subtype.mp hc).analyticAt.differentiableAt.hasDerivAt

theorem tangent_mono (h : S ⊆ T) (x : S) :
    tangent x ≤ tangent (Set.inclusion h x) :=
  fun _ ⟨d, hd⟩ ↦ ⟨dHol (Set.inclusion h) x d, (derHol_dHol regAt_subtype_val
    (regAt_subtype.mpr regAt_subtype_val : HolAt (Set.inclusion h) x) d).trans hd⟩

/-- Transverse, or identically zero on some components. -/
def Good (S : Set V) (L : D) : Prop :=
  ∀ x : S, L x.val = 0 →
    (∃ w ∈ tangent x, L w ≠ 0) ∨ (∀ᶠ y in 𝓝 x, L y.val = 0)

theorem hol_restrict (L : D) (x : S) : HolAt (fun y : S ↦ L y.val) x :=
  (regAt_clm L).comp regAt_subtype_val

theorem surjective_dHol_of_tangent {x : S} (h : ∃ w ∈ tangent x, L w ≠ 0) :
    Surjective (dHol (fun y : S ↦ L y.val) x) := by
  rw [← surjective_derHol_iff]
  apply LinearMap.surjective_of_ne_zero
  intro e
  obtain ⟨_, ⟨d, rfl⟩, hd⟩ := h
  apply hd
  rw [← show fderiv ℂ L x.val = L from L.fderiv,
    ← derHol_fun (regAt_clm L) regAt_subtype_val, e]
  rfl

def slice (S : Set V) (L : D) : Set V := {x | x ∈ S ∧ L x = 0}

omit [Fintype ι] in
theorem slice_subset : slice S L ⊆ S := fun _ h ↦ h.1

private theorem slice_manifold (h : Cone S) (g : Good S L) (x : slice S L) :
    (∃ n, HasDim x n) ∧ HolImmersionAt Subtype.val x := by
  have := h.manifold
  let A : Set S := {y | L y.val = 0}
  let f : slice S L → A := fun t ↦ ⟨⟨_, t.property.1⟩, t.property.2⟩
  have hf : HolIsoAt f x :=
    ⟨regAt_subtype.mpr (regAt_subtype.mpr regAt_subtype_val),
      fun t ↦ ⟨_, t.val.property, t.property⟩,
      regAt_subtype.mpr (regAt_subtype_val.comp (f := Subtype.val) regAt_subtype_val),
      .rfl, .rfl⟩
  suffices (∃ n, HasDim (f x) n) ∧ HolImmersionAt Subtype.val (f x) from
    ⟨this.1.imp fun _ ↦ hf.hasDim_iff.mpr,
      (h.immersion _).comp (this.2.comp hf.holImmersionAt)⟩
  rcases g (f x).val (f x).property with hw | hw
  · have := (hasDim_cdim _).fiber (p := f x) (hasDim_cdim _) (hol_restrict L _)
      (surjective_dHol_of_tangent hw)
      (.of_forall fun y ↦ by rw [show L (f x).val.val = 0 from (f x).property]; rfl)
    exact ⟨⟨_, this.1⟩, this.2.1⟩
  · have e := HolIsoAt.subtype_val (p := f x) hw
    exact ⟨⟨_, e.hasDim_iff.mpr (hasDim_cdim _)⟩, e.holImmersionAt⟩

theorem Cone.of_good (h : Cone S) (g : Good S L) : Cone (slice S L) where
  manifold := ⟨fun x ↦ (slice_manifold h g x).1⟩
  immersion x := (slice_manifold h g x).2
  ne_zero x := h.ne_zero ⟨_, x.property.1⟩
  smul_mem x a ha := ⟨h.smul_mem ⟨_, x.property.1⟩ a ha, by rw [map_smul, x.property.2, smul_zero]⟩
  cocompact := by
    let i : slice S L → S := Set.inclusion slice_subset
    have e : Set.range i = {x | L x.val = 0} := Set.Subset.antisymm
      (by rintro _ ⟨x, rfl⟩; exact x.property.2)
      (fun x hx ↦ ⟨⟨_, x.property, hx⟩, rfl⟩)
    have hi : IsClosedEmbedding i := ⟨.inclusion _, by
      rw [e]
      exact isClosed_eq (L.continuous.comp continuous_subtype_val) continuous_const⟩
    obtain ⟨K, hK, hc⟩ := h.cocompact
    refine ⟨_, hi.isCompact_preimage hK, fun x ↦ ?_⟩
    obtain ⟨y, hy, a, ha, eq⟩ := hc (i x)
    have : L y.val = 0 := by
      apply (smul_eq_zero.mp (show a • L y.val = 0 by
        rw [← map_smul, ← eq]; exact x.property.2)).resolve_left ha
    exact ⟨⟨_, y.property, this⟩, hy, a, ha, eq⟩

section Rays

theorem Cone.radial (h : Cone S) (x : S) :
    ∃ c : ℂ → S, c 1 = x ∧ HolAt c 1 ∧
      ∀ᶠ t in 𝓝 (1 : ℂ), (c t).val = t • x.val := by
  classical
  let c (t : ℂ) := if ht : t ≠ 0 then (⟨_, h.smul_mem x t ht⟩ : S) else x
  have e : (fun t ↦ (c t).val) =ᶠ[𝓝 (1 : ℂ)] fun t ↦ t • x.val :=
    (eventually_ne_nhds one_ne_zero).mono fun t ht ↦ by simp [c, ht]
  exact ⟨c, Subtype.ext (e.eq_of_nhds.trans (one_smul _ _)), regAt_subtype.mpr
    ((regAt_id.smul regAt_const).congr e.symm), e⟩

theorem Cone.radial_tangent (h : Cone S) (x : S) :
    x.val ∈ tangent x ∧
      (tangent x ≤ ℂ ∙ x.val → ∀ᶠ y in 𝓝 x, y.val ∈ ℂ ∙ x.val) := by
  have := h.manifold
  obtain ⟨c, rfl, hc, hv⟩ := h.radial x
  let l := ContinuousLinearMap.toSpanSingleton ℂ (c 1).val
  have hd (d) : derHol Subtype.val _ (dHol c 1 d) = tgModel 1 d • (c 1).val := by
    rw [derHol_dHol regAt_subtype_val hc, derHol_congr (g := l) hv, derHol_eq (regAt_clm l),
      l.fderiv]
    rfl
  refine ⟨⟨dHol c 1 ((tgModel _).symm 1), by rw [hd]; simp⟩, fun ht ↦ ?_⟩
  have b : HolIsoAt c 1 := by
    apply HolIsoAt.of_bijective_dHol hc
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro d e
      have h0 := hd d
      rw [e, map_zero] at h0
      exact (LinearEquiv.map_eq_zero_iff _).mp ((smul_eq_zero.mp h0.symm).resolve_right (h.ne_zero _))
    · intro d
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (ht ⟨d, rfl⟩)
      refine ⟨(tgModel _).symm a, (injective_derHol_iff _ _).mpr
        (h.immersion _).injective_dHol ?_⟩
      rw [hd, LinearEquiv.apply_symm_apply, ha]
  rw [← b.map_nhds_eq]
  exact eventually_map.mpr (hv.mono fun t ht ↦ Submodule.mem_span_singleton.mpr ⟨t, ht.symm⟩)

variable (h : Cone S) (a : ℂ) (ha : a ≠ 0)

def Cone.scale (x : S) : S := ⟨a • x.val, h.smul_mem x a ha⟩

theorem Cone.hol_scale (x : S) : HolAt (h.scale a ha) x :=
  regAt_subtype.mpr (regAt_const.smul regAt_subtype_val)

theorem Cone.holIsoAt_scale (x : S) : HolIsoAt (h.scale a ha) x :=
  ⟨h.hol_scale a ha x, h.scale a⁻¹ (inv_ne_zero ha), h.hol_scale _ _ _,
    .of_forall fun _ ↦ Subtype.ext (inv_smul_smul₀ ha _),
    .of_forall fun _ ↦ Subtype.ext (smul_inv_smul₀ ha _)⟩

theorem Cone.scale_tangent (x : S) : tangent (h.scale a ha x) = tangent x := by
  let l : (V) →L[ℂ] V := a • ContinuousLinearMap.id _ _
  have hd (d) : derHol Subtype.val _ (dHol (h.scale a ha) x d) =
      a • derHol Subtype.val x d := by
    rw [derHol_dHol regAt_subtype_val (h.hol_scale a ha x)]
    change derHol (fun y ↦ l y.val) x d = _
    rw [derHol_fun (regAt_clm l) regAt_subtype_val, l.fderiv]
    rfl
  apply le_antisymm
  · rintro _ ⟨d, rfl⟩
    obtain ⟨d, rfl⟩ := (h.holIsoAt_scale a ha x).bijective_dHol.2 d
    rw [hd]
    exact Submodule.smul_mem _ _ ⟨_, rfl⟩
  · rintro _ ⟨d, rfl⟩
    exact ⟨dHol _ _ (a⁻¹ • d), by rw [hd, map_smul, smul_inv_smul₀ ha]⟩

end Rays

def size (S : Set V) : ℕ := Module.finrank ℂ (Submodule.span ℂ S)

theorem size_slice (hex : ∃ y : S, L y.val ≠ 0) :
    size (slice S L) < size S := by
  apply Submodule.finrank_lt_finrank_of_lt
  apply lt_of_le_not_ge (Submodule.span_mono slice_subset)
  intro e
  obtain ⟨y, hy⟩ := hex
  have : Submodule.span ℂ S ≤ L.ker :=
    e.trans (Submodule.span_le.mpr fun _ hx ↦ hx.2)
  exact hy (this (Submodule.subset_span y.property))

end OAI.NumberTheory.Transcendence.Analytic.Chow
