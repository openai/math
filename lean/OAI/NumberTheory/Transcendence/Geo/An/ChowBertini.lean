module

import Mathlib.LinearAlgebra.Dual.Lemmas
public import OAI.NumberTheory.Transcendence.Geo.An.ChowCone

import OAI.NumberTheory.Transcendence.Shared.AnalyticSard

/-!
# Hyperplane sections through a point

For a smooth punctured cone, we can slice by a good hyperplane through
any given point. Off its ray this follows generically from analytic Sard.
On the ray, immersion and inverse function theorem suffice.
-/

@[expose] public section

noncomputable section

open Filter Topology Function

namespace OAI.NumberTheory.Transcendence.Analytic.Chow

variable {ι : Type} [Fintype ι]

local notation "V" => ι → ℂ
local notation "D" => (ι → ℂ) →L[ℂ] ℂ

variable {S T : Set (ι → ℂ)} {L : (ι → ℂ) →L[ℂ] ℂ}

omit [Fintype ι] in
theorem Cone.exists_scalar (h : Cone S) (x : S) {v : V} (hx : x.val ∈ ℂ ∙ v) :
    ∃ a : ℂ, a ≠ 0 ∧ a • v = x.val := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hx
  exact ⟨a, by rintro rfl; exact h.ne_zero x (ha.symm.trans (zero_smul ..)), ha⟩

omit [Fintype ι] in
theorem Cone.span_eq (h : Cone S) (x : S) {v : V} (hx : x.val ∈ ℂ ∙ v) :
    ℂ ∙ x.val = ℂ ∙ v := by
  obtain ⟨_, ha, e⟩ := h.exists_scalar x hx
  rw [← e, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr ha)]


section Sard

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
  (u : P →L[ℂ] (ι → ℂ) →L[ℂ] ℂ)

/-- Vanishes to higher order. -/
private def Bad (L : D) (x : S) : Prop :=
  L x.val = 0 ∧ ∀ w ∈ tangent x, L w = 0

private theorem meagre_patch {n : ℕ} (e : Chart S (Cn n)) (q : P) :
    IsMeagre {p : P | ∃ x ∈ e.source, (u q) x.val ≠ 0 ∧ Bad (u p) x} := by
  let w := fun y ↦ (e.symm y).val
  let v := fun z : P × Cn n ↦ w z.2
  let f := fun z : P × Cn n ↦ z.1 - ((u z.1 (v z)) / (u q) (v z)) • q
  apply (AnalyticSard.meagre (𝕜 := ℂ) f).mono
  rintro p ⟨x, hx, hq, hp⟩
  obtain ⟨y, hy, rfl⟩ : ∃ y ∈ e.target, e.symm y = x :=
    ⟨_, e.map_source hx, e.left_inv hx⟩
  let z := (p, y)
  change (u q) (v z) ≠ 0 at hq
  have hz : f z = p := by
    have hh : u z.1 (v z) = 0 := hp.1
    dsimp only [f]
    rw [hh, zero_div, zero_smul]
    exact sub_zero p
  have hw : HolAt w y := regAt_subtype.mp (e.symm.regAt hy)
  have hv : AnalyticAt ℂ v z := hw.analyticAt.fun_comp (f := Prod.snd) analyticAt_snd
  have aq := ((u q).analyticAt _).fun_comp hv
  have af : AnalyticAt ℂ f z :=
    analyticAt_fst.sub ((((u.analyticAt_bilinear _).fun_comp
      (analyticAt_fst.prod hv)).div aq hq).smul analyticAt_const)
  refine ⟨z, ⟨af, fun sur ↦ ?_⟩, hz⟩
  obtain ⟨d, hd⟩ := sur q
  have eq : (fun b ↦ u (f b) (v b)) =ᶠ[𝓝 z] fun _ ↦ 0 := by
    filter_upwards [aq.continuousAt.eventually_ne hq] with b hb
    simp only [f, map_sub, map_smul, sub_apply, smul_apply,
      smul_eq_mul]
    rw [div_mul_cancel₀ _ hb, sub_self]
  have dv := hw.analyticAt.differentiableAt.hasFDerivAt.comp z
    (ContinuousLinearMap.snd ℂ P _).hasFDerivAt
  have dd := ((u.hasFDerivAt.comp z af.differentiableAt.hasFDerivAt).clm_apply dv)
  have h := DFunLike.congr_fun (dd.unique ((hasFDerivAt_const _ _).congr_of_eventuallyEq eq)) d
  change u (f z) (fderiv ℂ w y d.2) + u (fderiv ℂ f z d) (v z) = 0 at h
  have t : fderiv ℂ w y d.2 ∈ tangent (e.symm y) := by
    rw [← derHol_tgModel_symm hw]
    exact ⟨_, derHol_dHol regAt_subtype_val (e.symm.regAt hy) _⟩
  rw [hz, hd, hp.2 _ t, zero_add] at h
  exact hq h

private theorem residual_good_off [CManifold S] :
    ∀ᶠ p in residual P, ∀ x : S, (∃ q, u q x.val ≠ 0) → ¬ Bad (u p) x := by
  let I := Σ n, Chart S (Cn n) × P
  let U := fun i : I ↦ i.2.1.source ∩ {x | u i.2.2 x.val ≠ 0}
  obtain ⟨J, hJ, e⟩ := TopologicalSpace.isOpen_iUnion_countable U fun i ↦
    i.2.1.open_source.inter
      (isOpen_ne_fun ((u _).continuous.comp continuous_subtype_val) continuous_const)
  have := isMeagre_biUnion hJ (fun i _ ↦ meagre_patch u i.2.1 i.2.2)
  change ∀ᶠ p in residual P, p ∉ _ at this
  filter_upwards [this] with p hp x
  rintro ⟨q, hq⟩ hx
  obtain ⟨g, hg⟩ := hasDim_cdim x
  have : x ∈ ⋃ i ∈ J, U i := e.symm ▸ Set.mem_iUnion.mpr ⟨⟨_, g, q⟩, hg, hq⟩
  obtain ⟨i, hi, hh⟩ := Set.mem_iUnion₂.mp this
  exact hp (Set.mem_iUnion₂.mpr ⟨i, hi, x, hh.1, hh.2, hx⟩)

omit [FiniteDimensional ℂ P] in
private theorem residual_ne {y : V} (hy : ∃ p, u p y ≠ 0) :
    ∀ᶠ p in residual P, u p y ≠ 0 := by
  let f := u.flip y
  change IsMeagre (f.ker : Set P)
  apply IsNowhereDense.isMeagre
  rw [f.isClosed_ker.isNowhereDense_iff, ← Set.not_nonempty_iff_eq_empty]
  intro hh
  obtain ⟨p, hp⟩ := hy
  exact hp (show p ∈ f.ker from f.ker.eq_top_of_nonempty_interior' hh ▸ Submodule.mem_top)

private theorem residual_good (h : Cone S) (v : V)
    (sep : ∀ w ∉ ℂ ∙ v, ∃ p, u p w ≠ 0) :
    ∀ᶠ p in residual P, Good S (u p) := by
  have := h.manifold
  have hh : ∀ᶠ p in residual P, ∀ x : S, x.val ∈ ℂ ∙ v → ¬ tangent x ≤ ℂ ∙ v →
      ∃ w ∈ tangent x, u p w ≠ 0 := by
    by_cases hex : ∃ x : S, x.val ∈ ℂ ∙ v ∧ ¬ tangent x ≤ ℂ ∙ v
    swap
    · exact .of_forall fun _ x hx ht ↦ (hex ⟨x, hx, ht⟩).elim
    obtain ⟨x, hx, ht⟩ := hex
    obtain ⟨w, hw, hv⟩ := Set.not_subset.mp ht
    filter_upwards [residual_ne u (sep w hv)] with p hp y hy _
    obtain ⟨a, ha, e⟩ := h.exists_scalar y ((h.span_eq x hx).symm ▸ hy : y.val ∈ ℂ ∙ x.val)
    rw [← show h.scale a ha x = y from Subtype.ext e, h.scale_tangent]
    exact ⟨w, hw, hp⟩
  filter_upwards [hh, residual_good_off (S := S) u] with p hp hg x hx
  by_cases hv : x.val ∈ ℂ ∙ v
  · by_cases ht : tangent x ≤ ℂ ∙ v
    · right
      rw [← h.span_eq x hv] at ht
      filter_upwards [(h.radial_tangent x).2 ht] with y hy
      obtain ⟨a, e⟩ := Submodule.mem_span_singleton.mp hy
      rw [← e, map_smul, hx, smul_zero]
    exact Or.inl (hp x hv ht)
  left
  by_contra! he
  exact hg x (sep _ hv) ⟨hx, he⟩

private theorem exists_good (h : Cone S) (v : V)
    (sep : ∀ w ∉ ℂ ∙ v, ∃ p, u p w ≠ 0)
    {w} (hw : w ∉ ℂ ∙ v) :
    ∃ p, Good S (u p) ∧ u p w ≠ 0 := by
  have := FiniteDimensional.complete ℂ P
  exact (dense_of_mem_residual ((residual_good u h v sep).and (residual_ne u (sep w hw)))).nonempty

end Sard

theorem separate {v w : V} (h : w ∉ ℂ ∙ v) :
    ∃ L : D, L v = 0 ∧ L w ≠ 0 := by
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := ℂ ∙ v), Submodule.mem_dualCoannihilator] at h
  push Not at h
  obtain ⟨f, hf, hw⟩ := h
  exact ⟨f.toContinuousLinearMap, (Submodule.mem_dualAnnihilator _).mp hf v
    (Submodule.mem_span_singleton_self _), hw⟩

def Thin (S : Set V) : Prop := ∃ v, ∀ x : S, x.val ∈ ℂ ∙ v

theorem cone_slice (h : Cone S) (ht : ¬ Thin S) (v : V) :
    ∃ L : D, L v = 0 ∧ Good S L ∧ size (slice S L) < size S := by
  let P := (ContinuousLinearMap.apply ℂ ℂ v).ker
  have sep (w : V) (hw : w ∉ ℂ ∙ v) : ∃ p : P, P.subtypeL p w ≠ 0 :=
    let ⟨L, hv, hw⟩ := separate hw
    ⟨⟨L, hv⟩, hw⟩
  obtain ⟨x, hx⟩ : ∃ x : S, x.val ∉ ℂ ∙ v := not_forall.mp fun e ↦ ht ⟨v, e⟩
  obtain ⟨p, hg, hx⟩ := exists_good (P := P) P.subtypeL h v sep hx
  exact ⟨p.val, p.property, hg, size_slice ⟨x, hx⟩⟩

end OAI.NumberTheory.Transcendence.Analytic.Chow
