module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.RippleUse
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.MotionAPI
public import OAI.AlgebraicGeometry.Langlands.Berk.Curves
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Window

import OAI.NumberTheory.Langlands.LatticeModifications.SizeBasic
import OAI.AlgebraicGeometry.Langlands.Berk.Inner

/-!
# Transfer to the swept limit via uniform arc perturbation

This infimal relaxation takes place in string space directly, with its
deep-agreement balls; no chart comparison of model coordinates is required
for this step.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene

open AlgebraicGeometry.Langlands

open Berk Sampling Filter Set Topology

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
  {I : Type*} {U : UFrame I} {C : Scene S F} {c : I → Scene S F}
  {b M : ℝ} {w : S.Panel → ℝ}
  {u : ∀ i, (c i).Strings → ℝ} {trace : Set C.Strings}

variable [MotionAPI]
variable {A : Type} [NormedCommRing A] [NormedAlgebra F.K A]
      [IsUltrametricDist A] [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]

lemma stable_drift (x : C.Path A) : (C.drift U c).Stable x.strings :=
  fun t d => ⟨_, MotionAPI.eventually_near x (.const d) t, d, .of_forall fun _ _ h _ hy =>
    (Near.crossNear h).trans hy⟩

namespace Ripple

theorem through [Curves F.K] (h : C.Ripple U c b M w u trace)
    {N : ℕ} {x : C.Path A} (hA : IsCurve A) (hx : x.Harbor b N) (m : ℝ)
    (hc : Continuous (x.current w)) (hb : BddAbove (range (x.current w))) :
    WPSHOn (inner F.K A) fun z => -clip m (C.rise U c trace u (x.strings z) - ↑(x.current w z)) := by
  by_cases ht : ∃ z, x.strings z ∈ trace
  case neg =>
    push Not at ht
    simp only [rise_top (ht _), EReal.top_sub_coe, clip_top]
    intro y hy
    obtain ⟨e,he⟩ := hA.covered hy
    exact ⟨e,he,BLine.wpshAt_const _⟩
  have tr := h.tracer.path hA hx ht
  simp only [rise_eq (tr _)]
  obtain ⟨H,hH⟩ := hb
  refine Drift.Perturbs.curve (m := M - H) (isOpen_inner ..)
    (fun _ => hA.covered) ?_ (stable_drift x) hc m
  obtain ⟨r,hr⟩ := x.tune.exists_size
  obtain ⟨k,hk⟩ := MotionAPI.bounds S
  intro t d ε hε
  refine ⟨max 1 d + k*r, ?_⟩
  filter_upwards [h.path hA hx tr ε hε,h.converges (max 1 d + k*r)] with i hi hh y hy
  obtain ⟨p,hp,hp'⟩ := hk.perturb hr (lt_max_of_lt_left zero_lt_one) hh hy
  obtain ⟨lb,a,ha,ha'⟩ := hi p (hp.harbor hx)
    (fun z => (hp.crossNear z).mono (Shape.Depths.const_mono (le_max_left ..)))
  refine ⟨_,hp',fun z => (hp.crossNear z).mono (Shape.Depths.const_mono (le_max_right ..)),
    a,ha,fun z => sub_le_sub (lb z) (hH (mem_range_self z)),?_⟩
  simpa only [Path.current,hp.voltage] using ha'

theorem sweep (h : C.Ripple U c b M w u trace)
    {B : Set C.Strings} {s} (hs : 0 < s)
    (hsat : ∀ x ∈ B, C.ball x s ⊆ B) (hB : B ⊆ trace)
    (x : C.FlatArc A) (D : Set (A →ₐ[F.K] F.K))
    (hm : MapsTo x.strings D B)
    (dense : ∀ y ∈ B, ∀ t, ∃ z ∈ D, y ∈ C.ball (x.strings z) t) :
    (C.drift U c).Sweeps (fun i => ⋃ a ∈ B, C.crossBall (c i) a s) u
      D x.strings (Window M) := by
  intro d
  rcases B.eq_empty_or_nonempty with rfl|⟨x₀,h₀⟩
  · simp
  obtain ⟨t,ht,hx⟩ := x.small
  obtain ⟨z₀,hz₀,-⟩ := dense _ h₀ 1
  let T := max d (max s t)
  have st : s ≤ T := le_max_of_le_right (le_max_left ..)
  have hT := hs.trans_le st
  filter_upwards [h.converges T, h.flat (hB (hm hz₀)) t ht] with i hi hx' y hy
  obtain ⟨x',h₁⟩ := MotionAPI.transfer hT hi.symm y
  have h₂ : x' ∈ B := by
    obtain ⟨a,ha⟩ := mem_iUnion.mp hy
    obtain ⟨ha,hya⟩ := mem_iUnion.mp ha
    exact hsat a ha (CrossNear.near (CrossNear.trans hya
      (h₁.mono (Shape.Depths.const_mono st))))
  obtain ⟨z,hz,h₃⟩ := dense _ h₂ T
  obtain ⟨a,ha,e⟩ := MotionAPI.perturb_flat x hT hi ((Near.crossNear h₃).trans h₁.symm)
  have h₄ (p) : a.strings p ∈ C.crossBall (c i) (x.strings z₀) t :=
    (hx z₀ p).crossNear.trans ((ha.crossNear p).mono (Shape.Depths.const_mono
      (le_max_of_le_right (le_max_right ..))))
  refine ⟨a.strings,⟨z,hz,e⟩,fun z _ => (ha.crossNear z).mono
    (Shape.Depths.const_mono (le_max_left ..)),fun p => hx'.1 _ (h₄ p),?_⟩
  intro A' _ _ _ _ _ _ hA f
  simpa only [FlatArc.strings_map, Function.comp_apply] using hx'.2 hA (a.map f)
    (fun p => by rw [FlatArc.strings_map]; exact h₄ _)

theorem tracks (cap : WindowCapture F.K) (h : C.Ripple U c b M w u trace)
    {B : Set C.Strings} {s} (hs : 0 < s)
    (hsat : ∀ x ∈ B, C.ball x s ⊆ B) (hB : B ⊆ trace)
    {V V'} (hb : C.Booklet B V) (ht : (C.drift U c).Traces B V V') :
    InfTracks U (C.rise U c trace u) V B u V' (fun i => ⋃ x ∈ B, C.crossBall (c i) x s) := by
  obtain ⟨ι,_,x,a,ha,ha',map,dense,f,hf,eq⟩ := hb
  have sw := h.sweep hs hsat hB x (pt ⁻¹' {z | ∀ j, z (TateAlg.X j) ≤ ‖a‖}) (fun {_} => map _) dense
  have pe : (C.drift U c).Persists B (fun i => ⋃ x ∈ B, C.crossBall (c i) x s) :=
    fun x hx => ⟨s,.of_forall fun _ _ hy => mem_iUnion₂_of_mem hx hy⟩
  have good := sw.infTracks (stable_drift x.path) (fun {_} => map _) pe ht
    ((hf.comp continuous_pt.continuousOn (fun {_} => id)).congr (fun z hz => (eq z hz).symm))
    (cap M ha ha' _ f hf (fun _ hz => eq _ hz))
  constructor
  · intro p q hp hlo
    refine good.bound hp (fun x hx => ?_)
    simpa only [rise_eq (hB hx)] using hlo x hx
  · intro p x hx hx'
    rw [rise_eq (hB hx)] at hx'
    exact good.witness hx hx'

end Ripple
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene
