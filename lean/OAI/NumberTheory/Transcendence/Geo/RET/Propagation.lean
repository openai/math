module

public import OAI.NumberTheory.Transcendence.Geo.RET.Reduce
import OAI.NumberTheory.Transcendence.Geo.Point.Limits
import OAI.NumberTheory.Transcendence.Geo.An.Connectivity
import OAI.NumberTheory.Transcendence.Curves.PathTopology
import OAI.NumberTheory.Transcendence.Geo.Analytic.Bump
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Finite RET: propagating a section

Suppose we have a smooth morphism with section. We want a lift,
along a finite covering map, of a given continuous function on
the total space. We are given it on the section, and on a large
set of fibers; assume those fibers connected.

This suffices to get the lift everywhere. First propagate continuity
along the good fibers, then use removal.
-/

noncomputable section

open Set Filter Topology

namespace OAI.NumberTheory.Transcendence.Analytic

open OAI.NumberTheory.Transcendence.Curves

section

variable {E X Y B : Type} [TopologicalSpace E] [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace B]

public lemma continuousOn_fiberwise_lift
    {q : Y → B} {s : B → Y} {p : E → X} {f : Y → X}
    (hq : Continuous q) (ho : IsOpenMap q)
    (hs : Continuous s) (hqs : ∀ b, q (s b) = b)
    (hl : ∀ (y : Y), ∀ V ∈ 𝓝 y, ∃ U, IsOpen U ∧ y ∈ U ∧ U ⊆ V ∧
      ∀ b, IsPreconnected (U ∩ (q ⁻¹' {b})))
    (hp : IsCoveringMap p) (hf : Continuous f)
    {S : Set B} (hc : ∀ b ∈ S, IsPreconnected (q ⁻¹' {b}))
    (l : Y → E) (hw : ∀ y, q y ∈ S → p (l y) = f y)
    (hls : ContinuousOn (l ∘ s) S) (hlq : ∀ b ∈ S, ContinuousOn l (q ⁻¹' {b})) :
    ContinuousOn l (q ⁻¹' S) := by
  intro y₀ hy₀
  let b := q y₀
  let P (z) := ContinuousWithinAt l (q ⁻¹' S) z
  have step (y) (hy : q y = b) :
      ∃ U, IsOpen U ∧ y ∈ U ∧
        ((s b ∈ U ∨ ∃ z ∈ U, q z = b ∧ P z) →
        ∀ z ∈ U, q z = b → P z) := by
    obtain ⟨g, hg, hpg⟩ := hp.isLocalHomeomorph (l y)
    have hyS : q y ∈ S := by rw [hy]; exact hy₀
    have hfy : f y ∈ g.target := by rw [← hw y hyS, hpg]; exact g.map_source hg
    obtain ⟨U, hu, huy, ht, hU⟩ := hl y _ ((g.open_target.preimage hf).mem_nhds hfy)
    refine ⟨U, hu, huy, fun h => ?_⟩
    have cont {z} (hz : z ∈ U) : ContinuousAt (g.symm ∘ f) z :=
      (g.symm.continuousAt (ht hz)).comp hf.continuousAt
    let Good (c) := EqOn l (g.symm ∘ f) (U ∩ q ⁻¹' {c})
    have mkGood {c} (hc : c ∈ S) (z) (hz : z ∈ U) (hzq : q z = c)
        (hm : l z ∈ g.source) : Good c := by
      refine hp.eqOn_of_comp_eqOn (hU c) ((hlq _ hc).mono inter_subset_right)
        (fun _ hw => (cont hw.1).continuousWithinAt) ?_ ⟨hz, hzq⟩ ?_
      · rintro v ⟨hv, hvq : q _ = _⟩
        rw [Function.comp_apply, hw v (hvq.symm ▸ hc), hpg]
        exact (g.right_inv (ht hv)).symm
      · rw [Function.comp_apply, ← hw z (hzq.symm ▸ hc), hpg]
        exact (g.left_inv hm).symm
    have gb := mkGood hy₀ y huy hy hg
    have mem {z} (hz : z ∈ U) (hzq : q z = b) : l z ∈ g.source := by
      rw [gb ⟨hz, hzq⟩]
      exact g.map_target (ht hz)
    have ev : ∀ᶠ c in 𝓝[S] b, Good c := by
      rcases h with h | ⟨z, hz, hzq, hpz⟩
      · filter_upwards [self_mem_nhdsWithin,
          (hs.continuousAt.continuousWithinAt) (hu.mem_nhds h),
          hls b hy₀ (g.open_source.mem_nhds (mem h (hqs b)))]
          with c hc hsc hm
        exact mkGood hc _ hsc (hqs c) hm
      · rw [← hzq, nhdsWithin, ← ho.map_nhds_eq hq.continuousAt, ← map_inf_principal_preimage]
        change ∀ᶠ w in 𝓝[q ⁻¹' S] z, Good (q w)
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hu.mem_nhds hz),
          hpz (g.open_source.mem_nhds (mem hz hzq))]
          with w hq hw hm
        exact mkGood hq w hw rfl hm
    intro z hz hzq
    have ht : Tendsto q (𝓝[q ⁻¹' S] z) (𝓝[S] b) := by
      rw [← hzq]
      exact hq.continuousAt.continuousWithinAt.tendsto_nhdsWithin (mapsTo_preimage _ _)
    refine (cont hz).continuousWithinAt.congr_of_eventuallyEq ?_ (gb ⟨hz, hzq⟩)
    filter_upwards [ht.eventually ev, mem_nhdsWithin_of_mem_nhds (hu.mem_nhds hz)] with w h hw
    exact h ⟨hw, rfl⟩
  have hlc : IsLocallyConstant (fun y : Pfiber q b => P y.val) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro y
    obtain ⟨U, hu, hy, h⟩ := step y y.property
    filter_upwards [continuous_subtype_val.continuousAt (hu.mem_nhds hy)] with z hz
    exact propext ⟨fun hp => h (.inr ⟨z, hz, z.property, hp⟩) y hy y.property,
      fun hp => h (.inr ⟨y, hy, y.property, hp⟩) z hz z.property⟩
  have : PreconnectedSpace (Pfiber q b) := isPreconnected_iff_preconnectedSpace.mp (hc b hy₀)
  obtain ⟨_, _, hm, h⟩ := step (s b) (hqs b)
  exact (hlc.apply_eq_of_preconnectedSpace ⟨y₀, rfl⟩ ⟨_, hqs b⟩).mpr (h (.inl hm) _ hm (hqs b))

/-- Getting a global lift from lifts on fibers. -/
public lemma exists_lift_of_fiberwise
    [Plots Y] [CManifold Y] [T2Space E]
    {q : Y → B} {s : B → Y} {p : E → X} {f : Y → X}
    (hq : Continuous q) (ho : IsOpenMap q)
    (hs : Continuous s) (hqs : ∀ b, q (s b) = b)
    (hl : ∀ (y : Y), ∀ V ∈ 𝓝 y, ∃ U, IsOpen U ∧ y ∈ U ∧ U ⊆ V ∧
      ∀ b, IsPreconnected (U ∩ (q ⁻¹' {b})))
    (hp : FinCovering p) (hf : Continuous f)
    {S : Set B} (hL : HolLarge (q ⁻¹' S))
    (m : B → E) (hm : Continuous m)
    (h : ∀ b ∈ S, PreconnectedSpace (Pfiber q b) ∧
      ∃ l : Pfiber q b → E, Continuous l ∧ (∀ y, p (l y) = f y) ∧ l ⟨_, hqs b⟩ = m b) :
    ∃ g : Y → E, Continuous g ∧ ∀ y, p (g y) = f y := by
  classical
  choose l hl₁ hl₂ hl₃ using fun b hb => (h b hb).2
  let g₀ (y : Y) := if hy : q y ∈ S then l _ hy ⟨y, rfl⟩ else m (q y)
  have hw (b) (hb : b ∈ S) (y : Pfiber q b) : g₀ y = l b hb y := by
    obtain ⟨y, hy : q _ = _⟩ := y
    subst b
    exact dite_eq_left hb
  have he (y) (hy : q y ∈ S) : p (g₀ y) = f y :=
    (congrArg p (hw _ hy ⟨y, rfl⟩)).trans (hl₂ _ hy _)
  have hc := continuousOn_fiberwise_lift hq ho hs hqs hl hp.covering hf
    (fun b hb => isPreconnected_iff_preconnectedSpace.mpr (h b hb).1) g₀ he
    (hm.continuousOn.congr (fun b hb => (hw _ hb ⟨_, hqs b⟩).trans (hl₃ b hb)))
    (fun b hb => continuousOn_iff_continuous_domRestrict.mpr
      ((hl₁ b hb).congr (fun y => (hw _ hb y).symm)))
  obtain ⟨g, hg, hw', _⟩ := hL.extend_continuous hp.proper hp.finite_fiber
    hf hc.domRestrict (fun y => he y y.property)
  exact ⟨g, hg, hw'⟩

end

open AlgebraicGeometry
open CategoryTheory hiding IsConnected IsPreconnected

-- Variant of the slice argument in Geo/An/Propagation,
-- here needing a whole neighborhood basis.
private lemma smooth_local {S : Scheme} {Y B : SFT S} (q : Y ⟶ B) [Smooth q.hom]
    {s : S.pt ℂ} (y : Y.pt s) (V) (hV : V ∈ 𝓝 y) :
    ∃ U, IsOpen U ∧ y ∈ U ∧ U ⊆ V ∧ ∀ b, IsPreconnected (U ∩ (q.pt ⁻¹' {b})) := by
  obtain ⟨e, hy, he⟩ := Scheme.Hom.SmoothAt.exists_anOverChart
    (x := y) (q.hom.smoothAt _) q.over
  have ht : e.target ∩ (e.symm ⁻¹' V) ∈ 𝓝 (e y) := by
    have h := e.map_source hy
    exact inter_mem (e.open_target.mem_nhds h) ((e.symm.continuousAt h) (by rwa [e.left_inv hy]))
  obtain ⟨L', hL', R', hR', hsub⟩ := mem_nhds_prod_iff.mp ht
  obtain ⟨L, hLL, hl, hL⟩ := mem_nhds_iff.mp hL'
  obtain ⟨R, ⟨hr, hR, hc⟩, hRR⟩ :=
    (LocallyConnectedSpace.open_connected_basis _).mem_iff.mp hR'
  have h {z} (hz : z ∈ L ×ˢ R) := hsub (a := z) ⟨hLL hz.1, hRR hz.2⟩
  refine ⟨e.symm '' (L ×ˢ R), e.symm.isOpen_image_of_subset_source
    (hl.prod hr) (fun _ hz => (h hz).1), ⟨e y, ⟨hL, hR⟩, e.left_inv hy⟩,
    image_subset_iff.mpr (fun _ hz => (h hz).2), fun b => ?_⟩
  rw [← image_inter_preimage]
  apply IsPreconnected.image _ _ (e.symm.continuousOn.mono fun _ hz => (h hz.1).1)
  have hs : (L ∩ {b}).Subsingleton := subsingleton_singleton.anti inter_subset_right
  convert! hs.isPreconnected.prod hc.isPreconnected using 1
  have H {z} (hz : z ∈ L ×ˢ R) : q.pt (e.symm z) = z.1 :=
    (he _).symm.trans (congrArg Prod.fst (e.right_inv (h hz).1))
  exact Set.ext fun _ => ⟨fun hz => ⟨⟨hz.1.1, (H hz.1).symm.trans hz.2⟩, hz.1.2⟩,
    fun hz => ⟨⟨hz.1.1, hz.2⟩, (H ⟨hz.1.1, hz.2⟩).trans hz.1.2⟩⟩

section

variable {E X Y : Type} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y]
    {p : E → X} {f : Y → X}

public lemma _root_.OAI.NumberTheory.Transcendence.Curves.FinCovering.pullback
    [T2Space X] [T2Space Y] (hp : FinCovering p) (hf : Continuous f) :
    FinCovering (fun z : {w : Y × E | f w.1 = p w.2} => z.val.1) := by
  have := Covering.t2Space hp.covering
  have hc : FinCovering (Prod.map (@id Y) p) := by
    refine .of_proper (isProperMap_id.prodMap hp.proper) (fun z => ?_)
    obtain ⟨e, he, he'⟩ := hp.covering.isLocalHomeomorph z.2
    exact ⟨(OpenPartialHomeomorph.refl Y).prod e, ⟨trivial, he⟩, by rw [he']; rfl⟩
  let G : Set (Y × X) := {w | f w.1 = w.2}
  let e : G ≃ₜ Y := {
    toFun := fun w => w.val.1
    invFun := fun y => ⟨(y, f y), rfl⟩
    left_inv := fun w => Subtype.ext (Prod.ext rfl w.property)
    right_inv := fun _ => rfl }
  have he : FinCovering e := .of_proper e.isProperMap e.isLocalHomeomorph
  exact he.comp (hc.restrictPreimage G)

/-- Through any point over f there is a lift. -/
@[expose] public def LiftThrough (p : E → X) (f : Y → X) : Prop :=
  ∀ y e, p e = f y → ∃ l : Y → E, Continuous l ∧ (∀ z, p (l z) = f z) ∧ l y = e

omit [TopologicalSpace X] in
public lemma LiftThrough.comp (h : LiftThrough p f)
    {Z : Type} [TopologicalSpace Z] {g : Z → Y} (hg : Continuous g) :
    LiftThrough p (f ∘ g) := by
  intro z e he
  obtain ⟨l, hl, hw, hlz⟩ := h (g z) e he
  exact ⟨l ∘ g, hl.comp hg, fun _ => hw _, hlz⟩

end

open SFT
variable {k : Type} [Field k] {B : SFT (Sp k)} {s : (Sp k).pt ℂ}
  {E X : Type} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

private lemma lift_after_cover [Smooth B.π] [Nonempty (B.pt s)] [T2Space X]
    (h : HasRET B s) (hp : FinCovering p) (hsurj : Function.Surjective p)
    {f : B.pt s → X} (hf : Continuous f) :
    ∃ (T : SFT (Sp k)) (i : T ⟶ B) (m : T.pt s → E),
      Nonempty T.X ∧ IsFinite i.hom ∧ Etale i.hom ∧
      Continuous m ∧ ∀ t, p (m t) = f (i.pt t) := by
  let W := {w : B.pt s × E | f w.1 = p w.2}
  have hc : FinCovering (fun z : W => z.val.1) := hp.pullback hf
  have := CManifold.lpc (B.pt s)
  have := Covering.locallyPath hc.covering
  obtain ⟨e, he⟩ := hsurj (f Classical.ofNonempty)
  let w : W := ⟨(_, e), he.symm⟩
  have := Covering.t2Space hp.covering
  let U := connectedComponent w
  have hu : IsClopen U := isClopen_connectedComponent
  have : ConnectedSpace U := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  obtain ⟨T, i, a, hi, hi', hw⟩ := h _ (hc.comp (.subtype hu))
  refine ⟨T, i, fun t => (a.symm t).val.val.2, ⟨(a Classical.ofNonempty).val.support⟩,
    hi, hi', by fun_prop, fun t => ?_⟩
  have : i.pt t = (a.symm t).val.val.1 := by
    simpa using congrFun hw (a.symm t)
  rw [this]
  exact (a.symm t).val.property.symm

variable [Countable k]

private lemma large_generic {Y : SFT (Sp k)} [Smooth Y.π] [IrreducibleSpace B.X]
    (q : Y ⟶ B) [Smooth q.hom] (s : (Sp k).pt ℂ) :
    HolLarge {y : Y.pt s | (q.pt y).val.support = genericPoint B.X} := by
  have := HasBump.locallyCompactSpace (Y.pt s)
  have := B.π.firstCountableTopology
  refine (generic_support_large (f := fun y : Y.pt s => (q.pt y).val)
    (fun y => (q.hom.regAt_an q.over y).subtype_val)
    (fun y => genericPoint_specializes _) ?_).1
  intro U ho huz
  exact (B.dense_complex_pt_open s ho (ho.dense ⟨_, huz⟩)).preimage
    (q.hom.isOpenMap_an q.over)

section

variable {S : Scheme} {A D : SFT S} {r : S.pt ℂ}

@[expose] public def fiberAn (q : D ⟶ A) (a : A.pt r) :
    Pfiber q.pt a ≃ₜ q.hom.An a.val where
  toFun d := ⟨d.val.val, by
    have := congrArg Subtype.val (show q.pt d.val = a from d.property)
    exact this⟩
  invFun d := ⟨⟨d.val, by rw [← q.over, Scheme.pt.pt_comp, d.property, a.property]⟩,
    Subtype.ext d.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end

open CategoryTheory.Limits

/-- Propagation principle for the induction step.

Given a smooth family D/B with section and a map on D to lift through
a finite covering. Suppose:
* restrictions to generic fibers lift through any point;
* such fibers are preconnected;
* B has RET.

Then, after some finite étale change, the map lifts.
-/
public lemma lift_relative [T2Space X]
    [IrreducibleSpace B.X] [Smooth B.π] [Nonempty (B.pt s)]
    (h : HasRET B s)
    {D : SFT (Sp k)} (q : D ⟶ B) [Smooth q.hom]
    (j : B ⟶ D) (hj : j ≫ q = 𝟙 _)
    (hp : FinCovering p) (hsurj : Function.Surjective p)
    {f : D.pt s → X} (hf : Continuous f)
    (hgen : ∀ b : B.pt s, b.val.support = genericPoint B.X →
      PreconnectedSpace (Pfiber q.pt b) ∧
      LiftThrough p (fun z : Pfiber q.pt b => f z.val)) :
    ∃ (Y : SFT (Sp k)) (r : Y ⟶ D) (l : Y.pt s → E),
      Nonempty Y.X ∧ IsFinite r.hom ∧ Etale r.hom ∧
      Continuous l ∧ ∀ y, p (l y) = f (r.pt y) := by
  obtain ⟨T, i, m, hT, hi, hi', hm, hw⟩ := lift_after_cover h hp hsurj (hf.comp (j.continuous_pt s))
  let Y := pullback q i
  let r : Y ⟶ D := pullback.fst q i
  let q' : Y ⟶ T := pullback.snd q i
  have pb := pullback_hom q i
  have : Smooth q'.hom := MorphismProperty.of_isPullback (P := @Smooth) pb inferInstance
  have : Smooth (q' ≫ i).hom := by rw [SFT.comp_hom]; infer_instance
  have : Smooth Y.π := by rw [← (q' ≫ i).over]; infer_instance
  let j' : T ⟶ Y := pullback.lift (i ≫ j) (𝟙 T) (by rw [Category.assoc, hj]; simp)
  have hj' (t : T.pt s) : q'.pt (j'.pt t) = t := by
    rw [← pt_comp, show j' ≫ q' = _ from pullback.lift_snd .., pt_id]
  let S : Set (T.pt s) := {t | (i.pt t).val.support = genericPoint B.X}
  have hL : HolLarge (q'.pt ⁻¹' S) := by
    simpa only [S, preimage_ofPred_eq, pt_comp] using large_generic (q' ≫ i) s
  have := Covering.t2Space hp.covering
  refine (exists_lift_of_fiberwise
    (q'.continuous_pt s) (q'.hom.isOpenMap_an q'.over) (j'.continuous_pt s) hj'
    (smooth_local q') hp (hf.comp (r.continuous_pt s)) hL m hm ?_).elim (fun l hl =>
      ⟨Y, r, l, hT.map j'.hom,
      MorphismProperty.of_isPullback (P := @IsFinite) pb.flip hi,
      MorphismProperty.of_isPullback (P := @Etale) pb.flip hi', hl.1, hl.2⟩)
  intro t ht
  obtain ⟨hc, hlift⟩ := hgen (i.pt t) ht
  let e : Pfiber q'.pt t ≃ₜ Pfiber q.pt (i.pt t) :=
    (fiberAn q' t).trans ((pb.anHomeomorph rfl).trans (fiberAn q (i.pt t)).symm)
  have hl : LiftThrough p (fun z : Pfiber q'.pt t => f (r.pt z.val)) :=
    hlift.comp e.continuous
  refine ⟨e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous, hl ⟨_, hj' t⟩ (m t) ?_⟩
  rw [hw]
  change _ = f (r.pt (j'.pt t))
  rw [← pt_comp, show j' ≫ r = _ from pullback.lift_fst .., pt_comp]
  rfl

end OAI.NumberTheory.Transcendence.Analytic
