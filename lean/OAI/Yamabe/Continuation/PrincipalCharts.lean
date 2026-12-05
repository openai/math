module

public import OAI.Yamabe.Continuation.LocalSplitting
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Algebra.Group.Basic

namespace OAI

/-! Principal bundle utilities for the double-fibration argument. -/

open Set Topology TopologicalSpace Function

set_option autoImplicit false

public section
namespace Yamabe.Continuation.RationalCohomology

section
variable {X B D : Type} [TopologicalSpace X] [TopologicalSpace D]

/-- A parametrization of a restricted total space. -/
structure BundleChart (p : X → B) (U : Set B) (f : D → X) : Prop where
  emb : IsEmbedding f
  covers : range f = p ⁻¹' U

namespace BundleChart
variable {p : X → B} {U : Set B} {f : D → X}

theorem val : BundleChart p U (Subtype.val : ↥(p ⁻¹' U) → X) := ⟨.subtypeVal, Subtype.range_val⟩

theorem mem (h : BundleChart p U f) (d : D) : p (f d) ∈ U :=
  show f d ∈ p ⁻¹' U from h.covers ▸ mem_range_self d

theorem exists_eq (h : BundleChart p U f) {x : X} (hx : p x ∈ U) : ∃ d, f d = x :=
  show x ∈ range f from h.covers.symm ▸ (show x ∈ p ⁻¹' U from hx)

@[expose] noncomputable def equiv (h : BundleChart p U f) : D ≃ₜ ↥(p ⁻¹' U) :=
  h.emb.toHomeomorph.trans (Homeomorph.setCongr h.covers)

theorem equiv_apply (h : BundleChart p U f) (d : D) : (h.equiv d).val = f d := rfl

theorem oe [TopologicalSpace B] (h : BundleChart p U f) (hp : Continuous p) (hu : IsOpen U) :
    IsOpenEmbedding f :=
  ⟨h.emb, by rw [h.covers]; exact hu.preimage hp⟩

theorem of_inverse (hf : Continuous f) (hfU : ∀ d, p (f d) ∈ U)
    (g : ↥(p ⁻¹' U) → D) (hg : Continuous g)
    (hl : ∀ d, g ⟨f d,hfU d⟩ = d) (hr : ∀ x, f (g x) = x.val) : BundleChart p U f := by
  let e : D ≃ₜ ↥(p ⁻¹' U) :=
    ⟨⟨_,_,hl,fun x => Subtype.ext (hr x)⟩, hf.subtype_mk _, hg⟩
  exact ⟨show IsEmbedding (Subtype.val ∘ e) from .comp .subtypeVal e.isEmbedding,
    Subset.antisymm (by rintro _ ⟨d,rfl⟩; exact hfU d)
      fun _ h => ⟨_,hr ⟨_,h⟩⟩⟩

end BundleChart
end

namespace Sections
variable {X B Y : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace Y]
  {p : X → B} {g : Y → X}

/-- Test splitness after a local open parametrization of the target. -/
theorem intro (h : ∀ b : B, ∃ (D : Type) (_ : TopologicalSpace D)
    (e : D → B), IsOpenEmbedding e ∧ b ∈ range e ∧
    ∃ t : D → X, Continuous t ∧ ∀ d, p (t d) = e d) : HasLocalSections p := by
  intro b
  obtain ⟨D,_,e,he,hb,t,ht,hpt⟩ := h b
  let k := he.isEmbedding.toHomeomorph
  refine ⟨_, he.isOpen_range, hb, ⟨_,ht.comp k.symm.continuous⟩, fun u => ?_⟩
  exact (hpt _).trans (congrArg Subtype.val (k.apply_symm_apply u))

theorem desc (h : HasLocalSections (p ∘ g)) (hg : Continuous g) : HasLocalSections p := by
  intro b
  obtain ⟨U,ho,hb,s,hs⟩ := h b
  exact ⟨U,ho,hb,⟨_,hg.comp s.continuous⟩,hs⟩

theorem surj (h : HasLocalSections p) : Surjective p := by
  intro b
  obtain ⟨U,_,hb,s,hs⟩ := h b
  exact ⟨_,hs ⟨b,hb⟩⟩

theorem comp (hp : HasLocalSections p) (hg : HasLocalSections g) : HasLocalSections (p ∘ g) := by
  refine Sections.intro fun b => ?_
  obtain ⟨U,ho,hb,s,hs⟩ := hp b
  obtain ⟨V,hv,hb',t,ht⟩ := hg (s ⟨b,hb⟩)
  refine ⟨↥(s ⁻¹' V), _, Subtype.val ∘ Subtype.val,
    ho.isOpenEmbedding_subtypeVal.comp ((hv.preimage s.continuous).isOpenEmbedding_subtypeVal),
    ⟨⟨⟨b,hb⟩,hb'⟩,rfl⟩, t ∘ V.restrictPreimage s,
    t.continuous.comp s.continuous.restrictPreimage, fun d => ?_⟩
  exact (congrArg p (ht _)).trans (hs d.val)

theorem with_prod (hp : HasLocalSections p) :
    HasLocalSections (Prod.map (@id Y) p) := by
  rintro ⟨y,b⟩
  obtain ⟨U,ho,hb,s,hs⟩ := hp b
  refine ⟨Prod.snd ⁻¹' U, ho.preimage continuous_snd, hb,
    ⟨_, continuous_subtype_val.fst.prodMk
      (s.continuous.comp continuous_snd.restrictPreimage)⟩, fun d => ?_⟩
  exact Prod.ext rfl (hs _)

theorem small (hp : HasLocalSections p) {W : Set B} (ho : IsOpen W) {b : B} (hb : b ∈ W) :
    ∃ U : Set B, IsOpen U ∧ b ∈ U ∧ U ⊆ W ∧ ∃ s : C(U,X), ∀ u, p (s u) = u.val := by
  obtain ⟨V,hv,hb',s,hs⟩ := hp b
  exact ⟨W ∩ V, ho.inter hv, ⟨hb,hb'⟩, inter_subset_left,
    ⟨_,s.continuous.comp (continuous_inclusion inter_subset_right)⟩, fun _ => hs _⟩

theorem quotient (hp : HasLocalSections p) (hc : Continuous p) : IsQuotientMap p := by
  refine ⟨isCoinducing_iff.mpr fun W => ⟨?_,fun h => h.preimage hc⟩, surj hp⟩
  intro hw
  refine isOpen_iff_forall_mem_open.mpr fun b hb => ?_
  obtain ⟨U,ho,hb',s,hs⟩ := hp b
  refine ⟨_, ?_, ho.isOpenMap_subtype_val _ (hw.preimage s.continuous), ?_⟩
  · rintro _ ⟨u,hu,rfl⟩
    exact hs u ▸ (show p (s u) ∈ W from hu)
  · exact ⟨⟨b,hb'⟩, show p (s _) ∈ W by rw [hs]; exact hb, rfl⟩

end Sections

/-- A topological principal bundle with an explicit left action.

We use the `track` property (the transporter depends continuously on
a pair of points in a fiber) and existence of local sections as our
local triviality criterion.
-/
structure Principal (G X B : Type) [TopologicalSpace G] [Group G]
    [TopologicalSpace X] [TopologicalSpace B] where
  p : X → B
  cont : Continuous p
  split : HasLocalSections p
  act : G → X → X
  action : Continuous (Function.uncurry act)
  one (x) : act 1 x = x
  mul (g h x) : act (g*h) x = act g (act h x)
  free (x) : Injective (act · x)
  orbit (x y) : p x = p y ↔ ∃ g, act g x = y
  track {Z : Type} [TopologicalSpace Z] (x : Z → X) (g : Z → G) (hx : Continuous x)
    (hy : Continuous (fun z => act (g z) (x z))) : Continuous g

namespace Principal
variable {G X B : Type} [TopologicalSpace G] [Group G]
    [TopologicalSpace X] [TopologicalSpace B] (P : Principal G X B)

theorem act_cont {Z : Type*} [TopologicalSpace Z] {g : Z → G} {x : Z → X}
    (hg : Continuous g) (hx : Continuous x) : Continuous (fun z => P.act (g z) (x z)) :=
  P.action.comp (hg.prodMk hx)

theorem proj_act (g x) : P.p (P.act g x) = P.p x := ((P.orbit _ _).mpr ⟨g,rfl⟩).symm

theorem frame {U : Set B} (s : C(U,X)) (hs : ∀ u, P.p (s u) = u.val) :
    BundleChart P.p U (fun z : U × G => P.act z.2 (s z.1)) := by
  let f (z : U × G) := P.act z.2 (s z.1)
  have hf : ∀ z, P.p (f z) = z.1.val := fun z => (P.proj_act ..).trans (hs _)
  let q := U.restrictPreimage P.p
  have hq : Continuous q := P.cont.restrictPreimage
  choose g hg using fun x => (P.orbit _ (Subtype.val x)).mp (hs (q x))
  have cg : Continuous g :=
    P.track (s ∘ q) g (s.continuous.comp hq)
      ((funext hg).symm ▸ continuous_subtype_val)
  have hmem : ∀ z, P.p (f z) ∈ U := fun z => (hf z).symm ▸ z.1.property
  refine BundleChart.of_inverse
    (P.act_cont continuous_snd (s.continuous.comp continuous_fst))
    hmem _ (hq.prodMk cg) ?_ hg
  intro z
  let x := (⟨f z,hmem z⟩ : ↥(P.p ⁻¹' U))
  have e : q x = z.1 := Subtype.ext (hf z)
  refine Prod.ext e (P.free (s z.1) (show P.act (g x) _ = f z from ?_))
  rw [← e]
  exact hg x

end Principal
end Yamabe.Continuation.RationalCohomology
end

end OAI
