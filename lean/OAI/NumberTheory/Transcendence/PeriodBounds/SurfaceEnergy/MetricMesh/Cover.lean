module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.ChartLifts
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Inclusions
import Mathlib.Topology.Homotopy.Lifting

/-!
# Covers of triangle surfaces

Lift existence; comparison via deck transformations; lifting an entire triangulation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh

open SurfaceMetric Set Filter Topology
open scoped NNReal

variable {ι J S T : Type} [TopologicalSpace S] [TopologicalSpace T]
  {M : Mesh ι} {p : ι → ℂ → S} {q : T → S}

section Existence

lemma exists_lift_patch {f : ℂ → S} (hf : ContinuousOn f patch)
    (hq : IsCoveringMap q) {z} (hz : z ∈ patch) {y} (hy : q y = f z) :
    ∃ g : ℂ → T, ContinuousOn g patch ∧ EqOn (q ∘ g) f patch ∧ g z = y := by
  classical
  have := convex_patch.locallyPathConnectedSpace
  have := convex_patch.contractibleSpace ⟨z,hz⟩
  obtain ⟨g,⟨e,t⟩,_⟩ := hq.existsUnique_continuousMap_lifts
    ⟨_,hf.domRestrict⟩ ⟨z,hz⟩ y hy
  refine ⟨fun w => if hw : w ∈ patch then g ⟨w,hw⟩ else y, ?_, ?_, by simpa [hz]⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact g.continuous.congr fun w => by simp
  · intro w hw
    simpa [hw] using congrFun t ⟨w,hw⟩

/-- Through a surjective covering, every face lifts. -/
lemma Mesh.Presents.exists_lifts (hp : M.Presents p) (hq : IsCoveringMap q)
    (surj : Function.Surjective q) : ∃ ℓ, Lifts p q ℓ := by
  choose y hy using fun i => surj (p i core)
  choose ℓ cont eq _ using fun i =>
    exists_lift_patch (hp.continuous i) hq core_mem (hy i)
  exact ⟨ℓ,cont,eq⟩

/-- Complete sheets from matching fiber cardinality. -/
lemma Mesh.Presents.exists_sheets_of_equiv (hp : M.Presents p) (hq : IsCoveringMap q)
    (e : ∀ x, J ≃ (q ⁻¹' {x})) :
    ∃ ℓ : ι × J → ℂ → T, Sheets p q ℓ := by
  choose ℓ cont eq through using fun b : ι × J =>
    exists_lift_patch (hp.continuous b.1) hq core_mem
      (show q (e _ b.2) = p b.1 core from (e _ b.2).property)
  refine ⟨ℓ,⟨cont,eq⟩,?_⟩
  intro i z hz
  refine ⟨fun j _ => eq (i,j) hz, ?_, ?_⟩
  · intro j _ k _ hjk
    have := hq.eqOn_of_comp_eqOn convex_patch.isPreconnected (cont (i,j)) (cont (i,k))
      ((eq _).trans (eq (i,k)).symm) hz hjk core_mem
    rw [through, through] at this
    exact (e _).injective (Subtype.ext this)
  · intro y hy
    obtain ⟨f,hf,t,rfl⟩ := exists_lift_patch (hp.continuous i) hq hz hy
    obtain ⟨j,hj⟩ := (e (p i core)).surjective ⟨f core,t core_mem⟩
    refine ⟨j,trivial,hq.eqOn_of_comp_eqOn convex_patch.isPreconnected (cont (i,j)) hf
      ((eq _).trans t.symm) core_mem ?_ hz⟩
    exact (through _).trans (congrArg Subtype.val hj)

lemma Mesh.Presents.exists_sheets (hp : M.Presents p) (hq : IsCoveringMap q)
    {d : ℕ} (hd : 0 < d) (card : ∀ x, (q ⁻¹' {x}).ncard = d) :
    ∃ ℓ : ι × Fin d → ℂ → T, Sheets p q ℓ := by
  apply hp.exists_sheets_of_equiv hq
  intro x
  haveI := (finite_of_ncard_pos ((card x).symm ▸ hd)).to_subtype
  exact (Finite.equivFinOfCardEq (by simpa using card x)).symm

end Existence

namespace Lifts

variable {ℓ ℓ' : ι → ℂ → T} (h : Lifts p q ℓ)
include h

omit [TopologicalSpace S] in
lemma eq_apply (i) {z} (hz : z ∈ patch) : q (ℓ i z) = p i z := h.eq i hz

/-- Any two lifts differ facewise by deck transformations. -/
lemma change (h' : Lifts p q ℓ') (hq : Reg q) (i) :
    ∃ γ : deck q, EqOn (γ.val ∘ ℓ i) (ℓ' i) patch := by
  obtain ⟨γ,e⟩ := hq.transitive ((h.eq_apply i core_mem).trans (h'.eq_apply i core_mem).symm)
  refine ⟨γ,hq.cover.eqOn_of_comp_eqOn convex_patch.isPreconnected
    (γ.val.continuous.comp_continuousOn (h.continuous i)) (h'.continuous i) ?_ core_mem e⟩
  exact fun z hz => (deck_act γ _).trans (((h.eq i).trans (h'.eq i).symm) hz)

end Lifts

/-! ## Presentation upstairs -/

namespace Sheets
variable {ℓ : ι × J → ℂ → T} (h : Sheets p q ℓ)
include h

omit [TopologicalSpace S] in
lemma eq_apply (b) {z} (hz : z ∈ patch) : q (ℓ b z) = p b.1 z := h.lifts.eq b hz

omit [TopologicalSpace S] in
lemma inj (b c) (e : b.1 = c.1) {z} (hz : z ∈ patch) (eq : ℓ b z = ℓ c z) : b = c := by
  obtain ⟨i,j⟩ := b
  obtain ⟨k,m⟩ := c
  change i = k at e
  subst k
  exact Prod.ext rfl ((h.bij i hz).injOn trivial trivial eq)

omit [TopologicalSpace S] in
lemma column (j : J) : Lifts p q (fun i => ℓ (i,j)) :=
  ⟨fun _ => h.lifts.continuous _,fun _ => h.lifts.eq _⟩

lemma surj (hp : M.Presents p) (y : T) : ∃ b z, z ∈ patch ∧ ℓ b z = y := by
  obtain ⟨i,z,hz,he⟩ := hp.surj (q y)
  obtain ⟨j,_,hj⟩ := (h.bij i hz).surjOn (show y ∈ _ from he.symm)
  exact ⟨(i,j),z,hz,hj⟩

variable (hp : M.Presents p) (hq : IsCoveringMap q)
include hp hq

private lemma twin_exists (a : Edge (ι × J)) :
    let r (e : Edge (ι × J)) : Edge ι := (e.1.1,e.2)
    ∃ b, r b = M.twin (r a) ∧
      (r a ∈ M.rim → b = a) ∧
      (r a ∉ M.rim → ∀ t ∈ Icc (0:ℝ) 1,
        ℓ a.1 (M.side (r a) t) = ℓ b.1 (M.side (r b) (1-t))) := by
  intro r
  by_cases ha : r a ∈ M.rim
  · exact ⟨a,(M.fixed ha).symm,fun _ => rfl,fun h => (h ha).elim⟩
  let e := M.twin (r a)
  have h0 : (0 : ℝ) ∈ Icc 0 1 := by simp
  have he : q (ℓ a.1 (M.side (r a) 0)) = p e.1 (M.side e (1-0)) :=
    (h.eq_apply a.1 (M.side_mem _ h0)).trans (hp.fits ha _ h0)
  obtain ⟨j,_,ej⟩ := (h.bij e.1 (M.side_mem e (one_sub_mem h0))).surjOn he
  refine ⟨((e.1,j),e.2),rfl,fun h => (ha h).elim,fun _ t ht => ?_⟩
  refine hq.eqOn_of_comp_eqOn
    (g₁ := ℓ a.1 ∘ M.side (r a)) (g₂ := ℓ (e.1,j) ∘ (fun t => M.side e (1-t)))
    isPreconnected_Icc ?_ ?_ ?_ h0 ej.symm ht
  · exact (h.lifts.continuous _).comp (M.continuous_side _).continuousOn (fun _ => M.side_mem _)
  · exact (h.lifts.continuous _).comp
      ((M.continuous_side _).comp' (continuous_const.sub continuous_id')).continuousOn
      (fun _ hs => M.side_mem _ (one_sub_mem hs))
  · intro s hs
    exact (h.eq_apply a.1 (M.side_mem _ hs)).trans ((hp.fits ha s hs).trans
      (h.eq_apply (e.1,j) (M.side_mem e (one_sub_mem hs))).symm)

private lemma link_exists :
    ∃ N, Mesh.Link N M Prod.fst ∧ N.Fits ℓ := by
  choose twin hproj fix fits using h.twin_exists hp hq
  set r : Edge (ι × J) → Edge ι := fun e => (e.1.1,e.2)
  have invol (a) : twin (twin a) = a := by
    by_cases ha : r a ∈ M.rim
    · rw [fix a ha, fix a ha]
    have hb : r (twin a) ∉ M.rim := by rw [hproj, M.twin_mem]; exact ha
    have e : r (twin (twin a)) = r a := by rw [hproj, hproj, M.twin_twin]
    have h0 : (0 : ℝ) ∈ Icc 0 1 := by simp
    have f := (fits a ha _ h0).trans (fits _ hb _ (one_sub_mem h0))
    rw [sub_sub_cancel, e] at f
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
    exact Prod.ext (h.inj _ _ e₁ (M.side_mem _ h0) f.symm) e₂
  exact ⟨⟨M.neg ∘ Prod.fst, twin, r ⁻¹' M.rim, invol, fix⟩,
    ⟨fun _ => rfl, fun a => (hproj a).symm, fun _ => Iff.rfl⟩, fits⟩

/-- The sheets give a triangulation upstairs projecting facewise. -/
lemma presents_link : ∃ N, Mesh.Presents N ℓ ∧ N.Link M Prod.fst := by
  obtain ⟨N,link,fits⟩ := h.link_exists hp hq
  refine ⟨N,⟨h.lifts.continuous,fits,h.surj hp,?_⟩,link⟩
  intro b z c w hz hw e
  have eq : p b.1 z = p c.1 w := by rw [← h.eq_apply b hz, ← h.eq_apply c hw, e]
  obtain ⟨d,ed,rel⟩ := link.rel_lift (hp.inj hz hw eq) b rfl
  have : d = c := h.inj _ _ ed hw ((fits.rel rel).symm.trans e)
  exact this ▸ rel

lemma presents :
    ∃ N, Mesh.Presents N ℓ ∧ N.neg = M.neg ∘ Prod.fst ∧ (M.Closed → N.Closed) := by
  obtain ⟨N,hN,link⟩ := h.presents_link hp hq
  exact ⟨N,hN,funext (fun i => (link.neg i).symm),link.closed⟩

end Sheets

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh
