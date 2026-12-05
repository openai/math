module

public import OAI.Yamabe.Manifolds.BundleTangentFrame
public import OAI.Yamabe.Manifolds.Thickness
import OAI.Yamabe.Manifolds.SmoothWithin.PartialDerivative
public import OAI.Yamabe.NormedInstances.Basic

namespace OAI

/-!
# The tangent map as a smooth vector bundle section
-/

public section
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 8

open Filter Topology Set
open scoped Yamabe.NormedInstances

namespace Yamabe.Manifolds

variable {X E : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Y F : Type*} [TopologicalSpace Y] [Space Y] [Model Y F]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {n : ℕ∞} {s : Set X} {x : X}

variable {m : ℕ∞} {a : X} {b : Y}

theorem SmoothWithin.diffWithin_tangentBundle [RegularModel X 1] [RegularModel Y 1] {f : X → Y}
    (hf : SmoothWithin 1 f s x) (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (ha : x ∈ chartSource a) (hb : f x ∈ chartSource b) :
    (((tangentBundle X).frame a x).arrowCongr ((tangentBundle Y).frame b (f x))).symm (diffWithin f s x) =
      diffWithin ((coord b ∘ f) ∘ chartInverse a) (chartImageOn a s) (fullChart a x) := by
  have hx' : fullChart a x ∈ chartImageOn a s := ⟨x, ⟨ha,hx⟩, rfl⟩
  have ha' : SmoothWithin 1 (chartInverse a) (chartImage a) (fullChart a x) :=
    RegularModel.smoothOn_chartInverse a _ (chartImageOn_subset _ _ hx')
  have hg : SmoothWithin 1 (coord b ∘ f) s (chartInverse a (fullChart a x)) := by
    rw [chartInverse_fullChart ha]
    exact (smoothAt_coord hb).comp_smoothWithin hf
  rw [diffWithin_comp hx' (hs.chartImageOn _) hg (ha'.mono (chartImageOn_subset ..)) (mapsTo_cbackOn ..),
      chartInverse_fullChart ha,
      diffWithin_mono hx' (hs.chartImageOn _) ha' (chartImageOn_subset ..),
      diffWithin_comp_smoothAt hx hs (smoothAt_coord hb) hf,
      tangentBundle_frame ha, tangentBundle_frame hb]
  rfl

variable {T : Type*} [TopologicalSpace T] [Space T] [RegularModel X n] [RegularModel Y n]

theorem SmoothWithin.smoothWithin_diffWithin_tangentBundle_right' {f : T × X → Y}
    {s : Set (T × X)} {z : T × X}
    (hf : SmoothWithin n f s z) (hm : m + 1 ≤ n) (hz : z ∈ s) (hs : ∀ t, UniqueDiffOnLeaves (Prod.mk t ⁻¹' s))
    (ha : z.2 ∈ chartSource a) (hb : f z ∈ chartSource b) :
    SmoothWithin m (fun p => (((tangentBundle X).frame a p.2).arrowCongr ((tangentBundle Y).frame b (f p))).symm
      (diffWithin (fun x => f (p.1,x)) (Prod.mk p.1 ⁻¹' s) p.2)) s z := by
  have hn : 1 ≤ n := le_trans le_add_self hm
  have : RegularModel X 1 := reg_of_le hn
  have : RegularModel Y 1 := reg_of_le hn
  let e (p : T × X) := ((p.1, (fullChart a p.2).1), coord a p.2)
  let g (q : (T × Param (Space.parameters X)) × E) := (q.1.1, chartInverse a (q.1.2, q.2))
  let u : Set ((T × Param (Space.parameters X)) × E) :=
    {q | (q.1.2, q.2) ∈ chartImageOn a (Prod.mk q.1.1 ⁻¹' s)}
  have hz' : e z ∈ u := ⟨_, ⟨ha,hz⟩, rfl⟩
  have ha' : ∀ᶠ p in 𝓝[s] z, p.2 ∈ chartSource a :=
    continuousWithinAt_snd.eventually ((isOpen_chartSource a).mem_nhds ha)
  have hb' : ∀ᶠ p in 𝓝[s] z, f p ∈ chartSource b :=
    hf.continuousWithinAt.eventually ((isOpen_chartSource b).mem_nhds hb)
  have he : SmoothWithin m e s z :=
    ((smoothWithin_fst.prodMk ((smoothAt_fullChart ha).comp_smoothWithin smoothWithin_snd).fst).prodMk
      ((smoothAt_coord ha).comp_smoothWithin smoothWithin_snd)).of_le (le_trans le_self_add hm)
  have maps : ∀ᶠ p in 𝓝[s] z, e p ∈ u := by
    filter_upwards [ha', eventually_mem_nhdsWithin] with p hp hx
    exact ⟨_, ⟨hp,hx⟩, rfl⟩
  have hg : SmoothWithin n g u (e z) :=
    smoothWithin_fst.fst.prodMk ((RegularModel.smoothOn_chartInverse a _ ⟨_,ha,rfl⟩).comp_of_eq
      (smoothWithin_fst.snd.prodMk smoothWithin_snd) (fun q hq => chartImageOn_subset a (Prod.mk q.1.1 ⁻¹' s) hq) rfl)
  have hg' := ((smoothAt_coord hb).comp_smoothWithin hf).comp_of_eq hg
    (fun q hq => mapsTo_cbackOn a (Prod.mk q.1.1 ⁻¹' s) hq)
    (Prod.ext rfl (chartInverse_fullChart ha))
  have hd := hg'.fderivWithin_right hm
    (fun p => (((hs p.1).chartImageOn a).slice p.2).uniqueDiffOn) hz'
  refine (hd.comp' he maps).congr_of_eventuallyEq_of_mem ?_ hz
  filter_upwards [hf.eventually, ha', hb', eventually_mem_nhdsWithin] with p hp hpa hpb hps
  have hp' : SmoothWithin 1 (fun x => f (p.1,x)) (Prod.mk p.1 ⁻¹' s) p.2 :=
    (hp.of_le hn).comp (smoothWithin_const.prodMk smoothWithin_id) (fun _ hx => hx)
  rw [hp'.diffWithin_tangentBundle hps (hs _) hpa hpb, diffWithin_param, diffWithin_selfModel]
  rfl

theorem SmoothWithin.smoothWithin_diffWithin_tangentBundle {f : X → Y}
    (hf : SmoothWithin n f s x) (hm : m + 1 ≤ n) (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (ha : x ∈ chartSource a) (hb : f x ∈ chartSource b) :
    SmoothWithin m (fun y => (((tangentBundle X).frame a y).arrowCongr ((tangentBundle Y).frame b (f y))).symm
      (diffWithin f s y)) s x := by
  have hg : SmoothWithin n (fun p => f p.2) (Prod.snd ⁻¹' s) (x,x) :=
    hf.comp_of_eq smoothWithin_snd (fun _ h => h) rfl
  have e : SmoothWithin m (fun x => (x,x)) s x := smoothWithin_id.prodMk smoothWithin_id
  have h := (hg.smoothWithin_diffWithin_tangentBundle_right' hm hx (fun _ => hs) ha hb).comp_of_eq
    e (fun _ h => h) rfl
  dsimp only [Function.comp_def] at h
  exact h

theorem SmoothWithin.smoothSectionWithin_diffWithin {f : X → Y}
    (hf : SmoothWithin n f s x) (hm : m + 1 ≤ n) (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) :
    ((tangentBundle X).hom ((tangentBundle Y).pull f)).SmoothSectionWithin m (diffWithin f s) s x :=
  hf.smoothWithin_diffWithin_tangentBundle hm hx hs (RegularModel.mem n _) (RegularModel.mem n _)

theorem SmoothAt.smoothSectionAt_diff {f : X → Y} (hf : SmoothAt n f x) (hm : m + 1 ≤ n) :
    ((tangentBundle X).hom ((tangentBundle Y).pull f)).SmoothSectionAt m (diff f) x := by
  have := reg_zero X n
  exact SmoothWithin.smoothSectionWithin_diffWithin hf hm (mem_univ _) uniqueDiffOnLeaves_univ

theorem SmoothOn.smoothSectionOn_diffWithin {f : X → Y} (hf : SmoothOn n f s) (hm : m + 1 ≤ n)
    (hs : UniqueDiffOnLeaves s) :
    ((tangentBundle X).hom ((tangentBundle Y).pull f)).SmoothSectionOn m (diffWithin f s) s :=
  fun x hx => (hf x hx).smoothSectionWithin_diffWithin hm hx hs

theorem Smooth.smoothSection_diff {f : X → Y} (hf : Smooth n f) (hm : m + 1 ≤ n) :
    ((tangentBundle X).hom ((tangentBundle Y).pull f)).SmoothSection m (diff f) :=
  fun x => (hf x).smoothSectionAt_diff hm

variable {f : T × X → Y} {t : Set T} {z : T × X}

theorem SmoothWithin.smoothSectionWithin_diffWithin_right' {s : Set (T × X)}
    (hf : SmoothWithin n f s z) (hm : m + 1 ≤ n) (hz : z ∈ s) (hs : ∀ t, UniqueDiffOnLeaves (Prod.mk t ⁻¹' s)) :
    (((tangentBundle X).pull Prod.snd).hom ((tangentBundle Y).pull f)).SmoothSectionWithin m
      (fun p => diffWithin (fun x => f (p.1,x)) (Prod.mk p.1 ⁻¹' s) p.2) s z :=
  hf.smoothWithin_diffWithin_tangentBundle_right' hm hz hs (RegularModel.mem n _) (RegularModel.mem n _)

theorem SmoothWithin.smoothSectionWithin_diffWithin_right
    (hf : SmoothWithin n f (t ×ˢ s) z) (hm : m + 1 ≤ n) (hz : z ∈ t ×ˢ s) (hs : UniqueDiffOnLeaves s) :
    (((tangentBundle X).pull Prod.snd).hom ((tangentBundle Y).pull f)).SmoothSectionWithin m
      (fun p => diffWithin (fun x => f (p.1,x)) s p.2) (t ×ˢ s) z := by
  have hslice (p : T) : UniqueDiffOnLeaves (Prod.mk p ⁻¹' (t ×ˢ s)) := by
    intro x hx
    rw [mk_preimage_prod_right (show p ∈ t from hx.1)]
    exact hs x hx.2
  have h := hf.smoothSectionWithin_diffWithin_right' hm hz hslice
  rw [Bundle.SmoothSectionWithin] at h ⊢
  exact h.congr_of_mem (fun p hp => by rw [mk_preimage_prod_right hp.1]) hz

theorem SmoothAt.smoothSectionAt_diff_right (hf : SmoothAt n f z) (hm : m + 1 ≤ n) :
    (((tangentBundle X).pull Prod.snd).hom ((tangentBundle Y).pull f)).SmoothSectionAt m
      (fun p => diff (fun x => f (p.1,x)) p.2) z := by
  have := reg_zero X n
  simpa only [Bundle.SmoothSectionAt, diff, preimage_univ] using
    SmoothWithin.smoothSectionWithin_diffWithin_right' hf hm (mem_univ z) (fun _ => uniqueDiffOnLeaves_univ)

end Yamabe.Manifolds

end

end

end OAI
