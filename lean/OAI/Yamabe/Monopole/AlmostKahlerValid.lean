module

public import OAI.Yamabe.Monopole.AlmostKahlerValidDef
public import OAI.Yamabe.Monopole.AlmostKahlerOrbits
import OAI.Yamabe.Monopole.AlmostKahlerTorsion
import OAI.Yamabe.Manifolds.FormWedge
import OAI.Yamabe.Manifolds.Solder.Orientation
import OAI.Yamabe.Manifolds.SmoothWithin.TangentMap
import OAI.Yamabe.Manifolds.Bundle.Tensors

namespace OAI

/-! Validity, congruence, pullback, forms. -/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

public section
namespace Yamabe.Monopole.TwistedAlmostKahler
open Manifolds Manifolds.Bundle
open Filter Topology
open scoped Yamabe.NormedInstances

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [RegularModel X ⊤]
    {x : X}
variable {Y F : Type} [TopologicalSpace Y] [Space Y] [Model Y F]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [RegularModel Y ⊤]
    {φ : Y → X} {y : Y}
variable {S : Type} [TopologicalSpace S] [Space S] {s : S}

omit [FiniteDimensional ℝ E] in
theorem mpull_id (a : X → TwistedAlmostKahler E) : mpull id a = a := by
  funext x
  rw [mpull, diff_id, pull_id]; rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem mpull_comp {Z G : Type} [TopologicalSpace Z] [Space Z] [Model Z G]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] [RegularModel Z ⊤]
    {f : X → Z} (hf : SmoothAt 1 f (φ y)) (hφ : SmoothAt 1 φ y) (a : Z → TwistedAlmostKahler G) :
    mpull (f ∘ φ) a y = mpull φ (mpull f a) y := by
  rw [mpull, diff_comp hf hφ, pull_comp]
  rfl

private theorem smoothSectionAt_pull {R : Type} [TopologicalSpace R] [Space R] {f : R → S} {r : R}
    (hf : SmoothAt ⊤ f r) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P : VectorBundle S V} {v} (hv : P.SmoothSectionAt ⊤ v (f r)) :
    (P.pull f).SmoothSectionAt ⊤ (v ∘ f) r := hv.pull hf

section Static

variable {o : Orientation X} {g : Riemannian X} {a : X → TwistedAlmostKahler E} {e : Solder X E4} {α : Form X ℝ 1}
variable {o' : Orientation X} {g' : Riemannian X} {a' : X → TwistedAlmostKahler E}
    {e' : Solder X E4} {α' : Form X ℝ 1}

section

omit [FiniteDimensional ℝ E] [RegularModel X ⊤]

theorem Presents.now (h : Presents o g a e α x) : Matches o g a e α x :=
  h.local_match.self_of_nhds

theorem Presents.pos (h : Presents o g a e α x) : 0 < (a x).q :=
  h.now.pos

theorem Presents.inv (h : Presents o g a e α x) : (e x).IsInvertible :=
  h.now.inv

theorem Presents.orient (h : Presents o g a e α x) : o x = e.orient x :=
  h.now.orient

theorem Presents.metric (h : Presents o g a e α x) : g x = e.metric x :=
  h.now.metric

theorem Presents.dr_alpha (h : Presents o g a e α x) : exteriorDerivative α x = omega (e x) :=
  h.now.dr_alpha

theorem Presents.represents (h : Presents o g a e α x) :
    Represents (g x) (a x) (e x) (bare e α x) (weighted e α (fun y => (a y).q) x) := by
  rw [h.now.data, h.now.metric]
  exact represents_ofFrame _ _ _ _ h.now.inv

theorem Presents.valid (h : Presents o g a e α x) : Valid o g a x :=
  ⟨_,_,h⟩

private theorem Presents.va_form (h : Presents o g a e α x)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ} (b : Alternating E4 V n) :
    ((1 : VectorBundle X V).forms n).SmoothSectionAt ⊤ (fun y => Alternating.pull (e y) b) x := by
  have hb : ((1 : VectorBundle X E4).alternatingTensors (1 : VectorBundle X V) n).SmoothSectionWithin ⊤ (fun _ => b) Set.univ x := by
    rw [alternatingTensors_one_one, smoothSectionWithin_one]
    exact smoothWithin_const
  exact h.theta.smoothSectionWithin.alternatingTensors_pull hb

theorem Presents.va_co (h : Presents o g a e α x) (j : Fin 4) :
    ((1 : VectorBundle X ℝ).forms 1).SmoothSectionAt ⊤ (fun y => co (e y) j) x :=
  h.va_form (co (.id ℝ E4) j)

theorem Presents.va_omega (h : Presents o g a e α x) :
    ((1 : VectorBundle X ℝ).forms 2).SmoothSectionAt ⊤ (fun y => omega (e y)) x := by
  simpa only [← omega_comp, ContinuousLinearMap.id_comp]
    using h.va_form (omega (.id ℝ E4))

theorem Presents.va_beta (h : Presents o g a e α x) :
    ((1 : VectorBundle X ℂ).forms 2).SmoothSectionAt ⊤ (fun y => beta (e y)) x := by
  simpa only [← beta_comp, ContinuousLinearMap.id_comp]
    using h.va_form (beta (.id ℝ E4))

end

omit [FiniteDimensional ℝ E] in
theorem Presents.dr_omega (h : Presents o g a e α x) :
    exteriorDerivative (fun y => omega (e y)) x = 0 := by
  rw [← exteriorDerivative_congr (show _ =ᶠ[𝓝 x] _ from h.local_match.mono fun _ hm => hm.dr_alpha)]
  exact exteriorDerivative_exteriorDerivative (h.alpha.of_le le_top)

omit [FiniteDimensional ℝ E] in
/-- Covariant derivative of h β is h N, for h = H q. -/
theorem Presents.dr_beta (h : Presents o g a e α x) (H : ℝ) :
    exteriorDerivative (fun y => (H * (a y).q) • beta (e y)) x +
      Complex.I • Alternating.scalarWedge (α x) ((H * (a x).q) • beta (e x)) =
    (H * (a x).q) • weighted e α (fun y => (a y).q) x := by
  rw [show (fun y => (H * (a y).q) • beta (e y)) =
      (fun y => H • (a y).q • beta (e y)) from funext fun _ => mul_smul ..,
    exteriorDerivative_const_smul H (fun y => (a y).q • beta (e y)),
    exteriorDerivative_smul (h.q.of_le le_top) (h.va_beta.of_le le_top), Alternating.castDegree_rfl,
    Alternating.scalarWedge_smul_right, smul_comm Complex.I]
  simp only [weighted, bare, logDiff, Alternating.scalarWedge_smul_left, smul_add, mul_smul,
    smul_inv_smul₀ h.pos.ne']
  abel

omit [FiniteDimensional ℝ E] in
private theorem Matches.congr_local (h : Matches o g a e α x)
    (ho : o' x = o x) (hg : g' x = g x)
    (ha : a' =ᶠ[𝓝 x] a) (he : e' =ᶠ[𝓝 x] e) (hα : α' =ᶠ[𝓝 x] α) :
    Matches o' g' a' e' α' x := by
  have hb : (fun y => beta (e' y)) =ᶠ[𝓝 x] (fun y => beta (e y)) :=
    he.mono fun _ hy => congrArg beta hy
  have hq : (fun y => (a' y).q) =ᶠ[𝓝 x] (fun y => (a y).q) :=
    ha.mono fun _ hy => congrArg TwistedAlmostKahler.q hy
  constructor
  · rw [ha.self_of_nhds]; exact h.pos
  · rw [he.self_of_nhds]; exact h.inv
  · rw [ho, h.orient]; simp only [Solder.orient, Orientation.ofCLM, he.self_of_nhds]
  · rw [hg, h.metric]; simp only [Solder.metric, he.self_of_nhds]
  · rw [exteriorDerivative_congr hα, he.self_of_nhds, h.dr_alpha]
  · simpa only [ofPresentation, weighted, bare, logDiff, exteriorDerivative_congr hb, diff_congr hq,
      ha.self_of_nhds, he.self_of_nhds, hα.self_of_nhds] using h.data

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] in
private theorem Presents.pull_data (h : Presents o g a e α (φ y))
    (hφ : SmoothAt ⊤ φ y) :
    mpull φ a y = ofPresentation (e.pull φ) (pullForm φ α) (fun t => (mpull φ a t).q) y := by
  let q := fun x => (a x).q
  have h1 : (fun t => beta ((e.pull φ) t)) = pullForm φ (fun x => beta (e x)) :=
    funext fun _ => beta_comp ..
  have hb : bare (e.pull φ) (pullForm φ α) y = Alternating.pull (diff φ y) (bare e α (φ y)) := by
    rw [bare, h1, exteriorDerivative_pullForm (h.va_beta.of_le le_top) (hφ.of_le le_top),
      show beta ((e.pull φ) y) = Alternating.pull (diff φ y) (beta (e (φ y))) from beta_comp ..,
      show pullForm φ α y = Alternating.pull (diff φ y) (α (φ y)) from rfl, ← Alternating.pull_scalarWedge]
    rfl
  have hl : logDiff (q ∘ φ) y = Alternating.pull (diff φ y) (logDiff q (φ y)) := by
    have hq : SmoothAt 1 q (φ y) := h.q.of_le le_top
    rw [logDiff, diff_comp hq (hφ.of_le le_top)]
    rfl
  have hw : weighted (e.pull φ) (pullForm φ α) (q ∘ φ) y =
      Alternating.pull (diff φ y) (weighted e α q (φ y)) := by
    rw [weighted, hb, hl,
      show beta ((e.pull φ) y) = Alternating.pull (diff φ y) (beta (e (φ y))) from beta_comp ..,
      ← Alternating.pull_scalarWedge]
    rfl
  change pull (diff φ y) (a (φ y)) = ofPresentation _ _ (q ∘ φ) y
  rw [h.now.data, ofPresentation, pull_ofFrame, ofPresentation, hb, hw]
  rfl

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] in
private theorem Presents.pull_matches (h : Presents o g a e α (φ y))
    (hφ : SmoothAt ⊤ φ y) (hL : (diff φ y).IsInvertible) :
    Matches (o.pull φ) (g.pull φ) (mpull φ a) (e.pull φ) (pullForm φ α) y := by
  refine ⟨h.pos, h.inv.comp hL, ?_, ?_, ?_, h.pull_data hφ⟩
  · rw [Solder.pull, Solder.orient_pullWithin _ _ _ hL h.inv]
    simp only [Orientation.pull, Orientation.pullWithin, h.orient]
  · rw [Riemannian.pull, Riemannian.pullWithin, h.metric]; rfl
  · rw [exteriorDerivative_pullForm (h.alpha.of_le le_top) (hφ.of_le le_top)]
    change Alternating.pull (diff φ y) (exteriorDerivative α (φ y)) = _
    rw [h.dr_alpha]
    exact (omega_comp ..).symm

end Static

section Family

variable {o : Orientation X} {g : S → Riemannian X} {a : S → X → TwistedAlmostKahler E}
    {e : S → Solder X E4} {α : S → Form X ℝ 1}
variable {o' : Orientation X} {g' : S → Riemannian X} {a' : S → X → TwistedAlmostKahler E}
    {e' : S → Solder X E4} {α' : S → Form X ℝ 1}

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
theorem FramePresentation.valid (h : FramePresentation o g a e α s x) : FrameValidity o g a s x :=
  ⟨_,_,h⟩

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
theorem FramePresentation.slice (h : FramePresentation o g a e α s x) :
    Presents o (g s) (a s) (e s) (α s) x := by
  have hf : SmoothAt ⊤ (Prod.mk s) x := smoothAt_const.prodMk smoothAt_id
  exact ⟨(smoothSectionAt_pull hf h.theta :), (smoothSectionAt_pull hf h.alpha :), (h.q.comp_of_eq hf rfl :), hf.continuousAt.eventually h.local_match⟩

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
theorem FrameValidity.slice (h : FrameValidity o g a s x) : Valid o (g s) (a s) x := by
  obtain ⟨_,_,hp⟩ := h
  exact hp.slice.valid

omit [FiniteDimensional ℝ E] in
theorem FramePresentation.eventually (h : FramePresentation o g a e α s x) :
    ∀ᶠ z in 𝓝 (s, x), FramePresentation o g a e α z.1 z.2 := by
  have hs : SmoothAt ⊤ Prod.snd (s,x) := smoothAt_snd
  have ht : (tangentBundle X).Regular ⊤ := regular_tangentBundle_of_le (m := ⊤) X le_top
  filter_upwards [h.theta.eventually (((ht x).hom regularAt_one).pull hs),
    h.alpha.eventually ((regular_forms _ x).pull hs), h.q.eventually,
    eventually_eventually_nhds.mpr h.local_match] with _ he hα hq hm
  exact ⟨he,hα,hq,hm⟩

omit [FiniteDimensional ℝ E] in
theorem FrameValidity.eventually (h : FrameValidity o g a s x) :
    ∀ᶠ z in 𝓝 (s, x), FrameValidity o g a z.1 z.2 := by
  obtain ⟨_,_,hp⟩ := h
  exact hp.eventually.mono fun _ h => h.valid

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
theorem FrameValidity.q (h : FrameValidity o g a s x) :
    SmoothAt ⊤ (fun z : S × X => (a z.1 z.2).q) (s, x) := by
  obtain ⟨_,_,hp⟩ := h
  exact hp.q

omit [FiniteDimensional ℝ E] in
theorem FramePresentation.congr' (h : FramePresentation o g a e α s x) (ho : o' =ᶠ[𝓝 x] o)
    (hg : ∀ᶠ z in 𝓝 (s, x), g' z.1 z.2 = g z.1 z.2)
    (ha : ∀ᶠ z in 𝓝 (s, x), a' z.1 z.2 = a z.1 z.2)
    (he : ∀ᶠ z in 𝓝 (s, x), e' z.1 z.2 = e z.1 z.2)
    (hα : ∀ᶠ z in 𝓝 (s, x), α' z.1 z.2 = α z.1 z.2) :
    FramePresentation o' g' a' e' α' s x := by
  refine ⟨h.theta.congr_of_eventuallyEq he, h.alpha.congr_of_eventuallyEq hα,
    h.q.congr_of_eventuallyEq (ha.mono fun _ hy => congrArg TwistedAlmostKahler.q hy), ?_⟩
  filter_upwards [h.local_match, continuousAt_snd.eventually ho, hg,
    eventually_eventually_nhds.mpr (ha.and (he.and hα))] with z hm ho hg heq
  have hc : Tendsto (Prod.mk z.1) (𝓝 z.2) (𝓝 z) := continuousAt_const.prodMk_nhds continuousAt_id
  have hx := hc.eventually heq
  exact hm.congr_local ho hg (hx.mono fun _ => And.left) (hx.mono fun _ h => h.2.1)
    (hx.mono fun _ h => h.2.2)

omit [FiniteDimensional ℝ E] in
theorem FramePresentation.congr (h : FramePresentation o g a e α s x) (ho : o' =ᶠ[𝓝 x] o)
    (hg : ∀ᶠ z in 𝓝 (s, x), g' z.1 z.2 = g z.1 z.2)
    (ha : ∀ᶠ z in 𝓝 (s, x), a' z.1 z.2 = a z.1 z.2) :
    FramePresentation o' g' a' e α s x :=
  h.congr' ho hg ha (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)

omit [FiniteDimensional ℝ E] in
theorem FrameValidity.congr (h : FrameValidity o g a s x) (ho : o' =ᶠ[𝓝 x] o)
    (hg : ∀ᶠ z in 𝓝 (s, x), g' z.1 z.2 = g z.1 z.2)
    (ha : ∀ᶠ z in 𝓝 (s, x), a' z.1 z.2 = a z.1 z.2) :
    FrameValidity o' g' a' s x := by
  obtain ⟨_,_,hp⟩ := h
  exact (hp.congr ho hg ha).valid

private theorem rej_alt {A B V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : VectorBundle A V) (f : B → A) :
    (P.alternatingTensors (1 : VectorBundle A ℝ) 1).pull f = (P.pull f).alternatingTensors 1 1 := rfl

omit [FiniteDimensional ℝ E] in
theorem FramePresentation.pull (h : FramePresentation o g a e α s (φ y))
    (hφ : SmoothAt ⊤ φ y) (hL : (diff φ y).IsInvertible) :
    FramePresentation (o.pull φ) (fun t => (g t).pull φ) (fun t => mpull φ (a t))
      (fun t => (e t).pull φ) (fun t => pullForm φ (α t)) s y := by
  let T := (tangentBundle X).pull (fun z : S × Y => φ z.2)
  let U := (tangentBundle Y).pull (@Prod.snd S Y)
  have hd := hφ.smoothSectionAt_diff (m := ⊤) le_top
  have hd' : (U.hom T).SmoothSectionAt ⊤ (fun z => diff φ z.2) (s,y) := by
    have h0 := smoothSectionAt_pull (smoothAt_snd (p := (s,y))) hd
    rw [← hom_pull, pull_pull] at h0
    exact h0
  have hf : SmoothAt ⊤ (fun z => (z.1, φ z.2)) (s,y) :=
    smoothAt_fst.prodMk (hφ.comp (smoothAt_snd (p := (s,y))))
  have he : (T.hom 1).SmoothSectionAt ⊤ (fun z => e z.1 (φ z.2)) (s,y) := by
    have h0 := smoothSectionAt_pull hf h.theta
    rw [pull_pull, ← hom_pull, pull_one] at h0
    exact h0
  have hα : (T.alternatingTensors 1 1).SmoothSectionAt ⊤ (fun z => α z.1 (φ z.2)) (s,y) := by
    have h0 := smoothSectionAt_pull hf h.alpha
    rw [pull_pull, forms, rej_alt] at h0
    exact h0
  refine ⟨?_, ?_, (h.q.comp_of_eq hf rfl :), ?_⟩
  · rw [← hom_pull, pull_one]
    exact (he.clm_comp hd' :)
  · rw [forms, rej_alt, SmoothSectionAt]
    exact hd'.smoothSectionWithin.alternatingTensors_pull hα.smoothSectionWithin
  have hi := SmoothSectionWithin.eventually_isInvertible hd' hL
  rw [nhdsWithin_univ] at hi
  filter_upwards [hf.continuousAt.eventually h.eventually,
    continuousAt_snd.eventually hφ.eventually, hi] with _ hp hφ hi
  exact hp.slice.pull_matches hφ hi

omit [FiniteDimensional ℝ E] in
theorem FrameValidity.pull (h : FrameValidity o g a s (φ y))
    (hφ : SmoothAt ⊤ φ y) (hL : (diff φ y).IsInvertible) :
    FrameValidity (o.pull φ) (fun t => (g t).pull φ) (fun t => mpull φ (a t)) s y := by
  obtain ⟨_,_,hp⟩ := h
  exact (hp.pull hφ hL).valid

variable {R : Type} [TopologicalSpace R] [Space R] {r : R} {f : R → S}

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
theorem FramePresentation.comp (h : FramePresentation o g a e α (f r) x) (hf : SmoothAt ⊤ f r) :
    FramePresentation o (g ∘ f) (a ∘ f) (e ∘ f) (α ∘ f) r x := by
  have hc : SmoothAt ⊤ (fun z => (f z.1, z.2)) (r,x) :=
    (hf.comp (smoothAt_fst (p := (r,x)))).prodMk smoothAt_snd
  exact ⟨(smoothSectionAt_pull hc h.theta :), (smoothSectionAt_pull hc h.alpha :), (h.q.comp_of_eq hc rfl :), hc.continuousAt.eventually h.local_match⟩

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
theorem FrameValidity.comp (h : FrameValidity o g a (f r) x) (hf : SmoothAt ⊤ f r) :
    FrameValidity o (g ∘ f) (a ∘ f) r x := by
  obtain ⟨_,_,hp⟩ := h
  exact (hp.comp hf).valid

end Family

section Static

variable {o : Orientation X} {g : Riemannian X} {a : X → TwistedAlmostKahler E} {e : Solder X E4} {α : Form X ℝ 1}
variable {o' : Orientation X} {g' : Riemannian X} {a' : X → TwistedAlmostKahler E}
    {e' : Solder X E4} {α' : Form X ℝ 1}

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
theorem Presents.const (h : Presents o g a e α x) (s : S) :
    FramePresentation o (fun _ => g) (fun _ => a) (fun _ => e) (fun _ => α) s x := by
  have hs : SmoothAt ⊤ Prod.snd (s,x) := smoothAt_snd
  exact ⟨(smoothSectionAt_pull hs h.theta :), (smoothSectionAt_pull hs h.alpha :), (h.q.comp_of_eq hs rfl :), hs.continuousAt.eventually h.local_match⟩

omit [FiniteDimensional ℝ E] in
theorem Presents.eventually (h : Presents o g a e α x) :
    ∀ᶠ y in 𝓝 x, Presents o g a e α y := by
  have hs : SmoothAt ⊤ (Prod.mk (0:ℝ)) x := smoothAt_const.prodMk smoothAt_id
  filter_upwards [hs.continuousAt.eventually (h.const (0:ℝ)).eventually] with y hy
  exact hy.slice

omit [FiniteDimensional ℝ E] in
theorem Valid.eventually (h : Valid o g a x) :
    ∀ᶠ y in 𝓝 x, Valid o g a y := by
  obtain ⟨_,_,hp⟩ := h
  exact hp.eventually.mono fun _ h => h.valid

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
theorem Valid.pos (h : Valid o g a x) : 0 < (a x).q := by
  obtain ⟨_,_,hp⟩ := h
  exact hp.pos

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
theorem Valid.q (h : Valid o g a x) : SmoothAt ⊤ (fun y => (a y).q) x := by
  obtain ⟨_,_,hp⟩ := h
  exact hp.q

omit [FiniteDimensional ℝ E] in
theorem Presents.congr' (h : Presents o g a e α x)
    (ho : o' =ᶠ[𝓝 x] o) (hg : g' =ᶠ[𝓝 x] g)
    (ha : a' =ᶠ[𝓝 x] a) (he : e' =ᶠ[𝓝 x] e) (hα : α' =ᶠ[𝓝 x] α) :
    Presents o' g' a' e' α' x := by
  have ht : Tendsto Prod.snd (𝓝 ((0:ℝ),x)) (𝓝 x) := continuousAt_snd
  exact ((h.const (0:ℝ)).congr' (g' := fun _ => g') (a' := fun _ => a')
    (e' := fun _ => e') (α' := fun _ => α') ho (ht.eventually hg) (ht.eventually ha)
    (ht.eventually he) (ht.eventually hα)).slice

omit [FiniteDimensional ℝ E] in
theorem Presents.congr (h : Presents o g a e α x)
    (ho : o' =ᶠ[𝓝 x] o) (hg : g' =ᶠ[𝓝 x] g) (ha : a' =ᶠ[𝓝 x] a) :
    Presents o' g' a' e α x :=
  h.congr' ho hg ha (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)

omit [FiniteDimensional ℝ E] in
theorem Valid.congr (h : Valid o g a x)
    (ho : o' =ᶠ[𝓝 x] o) (hg : g' =ᶠ[𝓝 x] g) (ha : a' =ᶠ[𝓝 x] a) :
    Valid o' g' a' x := by
  obtain ⟨_,_,hp⟩ := h
  exact (hp.congr ho hg ha).valid

omit [FiniteDimensional ℝ E] in
theorem Presents.pull (h : Presents o g a e α (φ y))
    (hφ : SmoothAt ⊤ φ y) (hL : (diff φ y).IsInvertible) :
    Presents (o.pull φ) (g.pull φ) (mpull φ a) (e.pull φ) (pullForm φ α) y :=
  ((h.const (0:ℝ)).pull hφ hL).slice

omit [FiniteDimensional ℝ E] in
theorem Valid.pull (h : Valid o g a (φ y))
    (hφ : SmoothAt ⊤ φ y) (hL : (diff φ y).IsInvertible) :
    Valid (o.pull φ) (g.pull φ) (mpull φ a) y := by
  obtain ⟨_,_,hp⟩ := h
  exact (hp.pull hφ hL).valid

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
theorem Valid.const (h : Valid o g a x) (s : S) :
    FrameValidity o (fun _ => g) (fun _ => a) s x := by
  obtain ⟨_,_,hp⟩ := h
  exact ⟨_,_,hp.const s⟩

end Static

end Yamabe.Monopole.TwistedAlmostKahler

end
end OAI
