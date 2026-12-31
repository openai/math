module

public import OAI.NumberTheory.Langlands.LFieldEnvelope
public import OAI.NumberTheory.Langlands.LFieldVisible
public import OAI.NumberTheory.Langlands.PlacesGalois
public import OAI.NumberTheory.Langlands.RamificationIndices

import OAI.NumberTheory.Langlands.FinPlace.FrobProjection
import OAI.NumberTheory.Langlands.PlacesMackey
import OAI.NumberTheory.Langlands.DegreeMap

/-!
# Prescribing a visible localization via a number field

Suppose a number field F has a chosen closure embedding over ℚ and
a localization into some local field over ℚp. Choose the visible
places compatible with this localization. Then absolute local Galois
elements produce labels over the visible place, with control on powers
of Frobenius. And if the localization has dense range, all labels in
the decomposition subgroup fixing F arise (also with degree control).
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands

namespace ClosureHom

variable {p : ℕ} [Fact p.Prime]
variable {F L : Type} [Field F] [NumberField F]
variable [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]

/-- Compatibility with a localization `a`. -/
structure LocalSquare (ι : ClosureHom ℚ F) (a : ClosureHom F L)
    (α : ClosureHom ℚ ℚ_[p]) (b : ClosureHom ℚ_[p] L) : Prop where
  continuous : Continuous b.base
  comp : b.comp α = a.comp ι

omit [NumberField F] [LocalFld L] [IsUltrametricDist L] in
theorem exists_localSquare (ι : ClosureHom ℚ F) (a : ClosureHom F L)
    (b : ClosureHom ℚ_[p] L) (hb : Continuous b.base) :
    ∃ α, LocalSquare ι a α b := by
  let α := ClosureHom.of (algebraMap ℚ ℚ_[p])
  obtain ⟨σ, h⟩ := exists_auto (b.comp α) (a.comp ι) (Subsingleton.elim ..)
  exact ⟨α.comp (.auto σ), hb, h⟩

namespace LocalSquare

open Langlands

variable {ι : ClosureHom ℚ F} {a : ClosureHom F L}
  {α : ClosureHom ℚ ℚ_[p]} {b : ClosureHom ℚ_[p] L}
  (h : LocalSquare ι a α b)
include h

omit [NumberField F] [LocalFld L] [IsUltrametricDist L] in
theorem galMap (s : AbsGal L) :
    α.galMap (b.galMap s) = ι.galMap (a.galMap s) := by
  rw [← comp_galMap_apply, h.comp, comp_galMap_apply]

omit [NumberField F] [LocalFld L] [IsUltrametricDist L] in
theorem decomp (K : GField) (s : AbsGal L) :
    K.proj (ι.galMap (a.galMap s)) ∈ (K.visible α).decomp ℚ := by
  rw [← h.galMap]
  exact K.localProj_decomp α _

omit [NumberField F] in
theorem inertia (K : GField) {s} (hs : s ∈ AbsGal.inertia L) :
    K.proj (ι.galMap (a.galMap s)) ∈ (K.visible α).inertia ℚ := by
  rw [← h.galMap]
  exact K.localProj_inertia α ((b.galMap_mem_inertia h.continuous s).mpr hs)

omit [NumberField F] in
theorem isFrobPow (K : GField) {s : AbsGal L} {i : ℤ}
    (hs : AbsGal.degree L s = .ofAdd i) :
    (K.visible α).IsFrobPow (K.proj (ι.galMap (a.galMap s))) (i * resDegree ℚ_[p] L) := by
  rw [← h.galMap]
  apply K.isFrobPow_localProj α
  rw [AbsGal.degree_galMap b h.continuous, hs]
  change resDegree ℚ_[p] L • (i : ZHat) = ((i * _ : ℤ) : ZHat)
  simp [mul_comm]

variable (ha : DenseRange a.base)
include ha

omit [IsUltrametricDist L] in
theorem range (t) :
    t ∈ b.range ↔ α.galMap t ∈ ι.range := by
  have hr : ι.IsLocRep α a b 1 := fun x => congrArg (fun c => c.bar x) h.comp
  simpa using (hr.mem_range_iff α.dense_padic ha h.continuous t).symm

variable {K : GField} (hK : LField.of ι ≤ K.toLField)
variable {g : K.G} (hg : ∃ σ, K.proj (ι.galMap σ) = g)
include hK hg

omit [IsUltrametricDist L] in
theorem lift {t} (ht : K.localProj α t = g) :
    ∃ s, b.galMap s = t ∧ K.proj (ι.galMap (a.galMap s)) = g := by
  obtain ⟨σ, hσ⟩ := hg
  obtain ⟨s, rfl⟩ := (h.range ha _).mpr
    (LField.mem_range_of_proj_eq hK (ht.trans hσ.symm) ⟨σ, rfl⟩)
  exact ⟨s, rfl, by rw [← h.galMap]; exact ht⟩

omit [IsUltrametricDist L] in
theorem decomp_lift (hd : g ∈ (K.visible α).decomp ℚ) :
    ∃ s, K.proj (ι.galMap (a.galMap s)) = g := by
  rw [← K.range_localProj] at hd
  obtain ⟨_, ht⟩ := hd
  obtain ⟨s, _, hs⟩ := h.lift ha hK hg ht
  exact ⟨s, hs⟩

theorem inertia_lift (hd : g ∈ (K.visible α).inertia ℚ) :
    ∃ s ∈ AbsGal.inertia L, K.proj (ι.galMap (a.galMap s)) = g := by
  rw [← K.map_localProj] at hd
  obtain ⟨_, ht, ht'⟩ := hd
  obtain ⟨s, rfl, hs⟩ := h.lift ha hK hg ht'
  exact ⟨s, (b.galMap_mem_inertia h.continuous s).mp ht, hs⟩

theorem isFrobPow_lift {i : ℤ} (hi : (K.visible α).IsFrobPow g i) :
    ∃ s, ∃ j : ℤ, K.proj (ι.galMap (a.galMap s)) = g ∧
      i = j * resDegree ℚ_[p] L ∧ AbsGal.degree L s = .ofAdd j := by
  obtain ⟨t, ht, ht'⟩ := (K.isFrobPow_visible ..).mp hi
  obtain ⟨s, rfl, hs⟩ := h.lift ha hK hg ht'
  rw [AbsGal.degree_galMap b h.continuous] at ht
  have hd := (b.base.local_resDegree_pos h.continuous).ne'
  have : NeZero (resDegree ℚ_[p] L) := ⟨hd⟩
  have : (resDegree ℚ_[p] L : ℤ) ∣ i := by
    change resDegree ℚ_[p] L • (AbsGal.degree L s).toAdd = (i : ZHat) at ht
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    simpa [nsmul_eq_mul] using congrArg (ZHat.toZMod (resDegree ℚ_[p] L)) ht.symm
  obtain ⟨j, rfl⟩ := this
  refine ⟨s, j, hs, mul_comm .., pow_left_injective hd ?_⟩
  refine ht.trans ?_
  change ((_ * j : ℤ) : ZHat) = resDegree ℚ_[p] L • (j : ZHat)
  simp

end LocalSquare
end ClosureHom

namespace GField

open Topology

/-- Finite quotients separate neighborhoods. Arbitrarily large base field. -/
theorem exists_detect (K₀ : GField) {T : Type*} [TopologicalSpace T] [CompactSpace T]
    (f : T → AbsGal ℚ) (hc : Continuous f) (hi : Function.Injective f)
    {x : T} (hx : f x = 1) {U : Set T} (hU : U ∈ 𝓝 x) :
    ∃ K ≥ K₀, ∀ y, K.proj (f y) = 1 → y ∈ U := by
  rw [(hc.isClosedEmbedding hi).isEmbedding.nhds_eq_comap, hx] at hU
  obtain ⟨V, hV, hv⟩ := hU
  obtain ⟨E, _, he⟩ := (krullTopology_mem_nhds_one_iff ..).mp hV
  let W : OpenSubgroup (AbsGal ℚ) := ⟨E.fixingSubgroup, E.fixingSubgroup_isOpen⟩
  let K := K₀ ⊔ (LField.fixed W).normal
  have hk := LField.U_le.mpr ((LField.le_normal _).trans
    (toLField_le.mpr (show (LField.fixed W).normal ≤ K from le_sup_right)))
  rw [LField.U_fixed] at hk
  exact ⟨K, le_sup_left, fun _ hy => hv (he (hk (K.proj_eq_one.mp hy)))⟩

/-- Unramified criterion in terms of projection of inertia via the canonical
localization. -/
theorem unram_iff (K : GField) (v : FinPlace ℚ) :
    v.Unram K ↔ ∀ t ∈ AbsGal.inertia v.Comp, K.proj (v.loc.galMap t) = 1 := by
  let i := v.loc.bar.comp K.emb
  obtain ⟨w, hw⟩ := FinPlace.exists_induces v.loc.base v.toPlace.denseRange i
    (DFunLike.congr_fun (Subsingleton.elim (i.comp _) ((algebraMap _ _).comp v.loc.base)))
  have hw' : w.restrict (algebraMap ℚ K) = v := by
    apply Place.finite.inj
    exact Place.ext fun x => (hw.norm_base x).symm.trans (v.toPlace.norm_algebraMap x)
  let r := K.proj.comp v.loc.galMap.toMonoidHom
  have hr (t : AbsGal v.Comp) (x) : t (i x) = i (r t x) := by
    change t (v.loc.bar _) = v.loc.bar (K.emb (K.proj (v.loc.galMap t) x))
    rw [K.emb_proj, v.loc.bar_galMap]
  rw [FinPlace.unram_iff_inertia hw', ← hw.map_inertia r hr, ← le_bot_iff,
    Subgroup.map_le_iff_le_comap]
  rfl

end GField
end OAI.NumberTheory.Langlands
