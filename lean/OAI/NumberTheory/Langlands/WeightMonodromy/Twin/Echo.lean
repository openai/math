module

public import Mathlib.Topology.MetricSpace.Bounded
public import OAI.NumberTheory.Langlands.WeightMonodromy.Twin.Axes
public import OAI.NumberTheory.Langlands.WeightMonodromy.Twin.Bass
public import OAI.NumberTheory.Langlands.WeightMonodromy.Twin.Cube

import OAI.Geometry.Langlands.CAT0Circumcenters
import OAI.NumberTheory.Langlands.ConeContraction
import OAI.NumberTheory.Langlands.UltraCAT0

/-!
# Gram centers

Circumcenter comparison for models, actual families, and translated families
of flags. Wrapper around `geoCenter`.
-/

@[expose] public section

open Bornology

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Twin

open Geometry.Langlands

variable {X Y I : Type*} [MetricSpace X] [MetricSpace Y]

structure Centers (x : I → X) (c : X) : Prop where
  bd : ∃ r, ∀ i, dist c (x i) ^ 2 ≤ r
  least : ∀ (z : X) (r), (∀ i, dist z (x i) ^ 2 ≤ r) → ∀ i, dist c (x i) ^ 2 ≤ r

variable {x : I → X} {c : X} {y : I → Y} {d : Y}

lemma Centers.pull (h : Centers y d)
    (hc : ∀ i, dist c (x i) ≤ dist d (y i))
    (hf : ∀ z, ∃ w, ∀ i, dist w (y i) ≤ dist z (x i)) :
    Centers x c where
  bd := h.bd.imp fun _ hr i ↦ (pow_le_pow_left₀ dist_nonneg (hc i) 2).trans (hr i)
  least z r hr := by
    obtain ⟨w, hw⟩ := hf z
    have hh := h.least w r fun i ↦ (pow_le_pow_left₀ dist_nonneg (hw i) 2).trans (hr i)
    exact fun i ↦ (pow_le_pow_left₀ dist_nonneg (hc i) 2).trans (hh i)

lemma Centers.bdd (h : Centers x c) : IsBounded (Set.range x) := by
  obtain ⟨r, hr⟩ := h.bd
  apply (Metric.isBounded_closedBall (x := c) (r := r + 1)).subset
  rintro _ ⟨i, rfl⟩
  rw [Metric.mem_closedBall, dist_comm]
  nlinarith [sq_nonneg (dist c (x i) - 1/2), hr i]

section

variable [CAT0 X] [CompleteSpace X]

lemma Centers.map [CAT0 Y] (h : Centers x c) {f : X → Y} (hf : Isometry f) :
    Centers (f ∘ x) (f c) := by
  refine h.pull (fun i ↦ (hf.dist_eq ..).le) fun z ↦ ?_
  have hc : GeoConvex (Set.range f) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ t _ _
    exact ⟨_, map_interp_of_dist_eq (fun a b ↦ (hf.dist_eq a b).le) (hf.dist_eq a b) t⟩
  have p := hc.isGeoProj hf.isUniformInducing.isComplete_range ⟨_, c, rfl⟩ z
  obtain ⟨w, hw⟩ := p.mem
  refine ⟨w, fun i ↦ ?_⟩
  rw [← hf.dist_eq, hw]
  exact p.dist_le (isGeoProj_self ⟨_, rfl⟩)

variable [Nonempty I] [Nonempty X]

lemma geoCenter_centers (hb : IsBounded (Set.range x)) :
    Centers x (geoCenter (Set.range x)) := by
  obtain ⟨r, hr, hp⟩ := geoCenter_exists_sqRadius (Set.range_nonempty x) hb
  refine ⟨⟨r, fun i ↦ hr _ ⟨_, rfl⟩⟩, fun z R hR i ↦ ?_⟩
  exact (hr _ ⟨_, rfl⟩).trans ((le_add_of_nonneg_right (sq_nonneg _)).trans
    (hp z R (by rintro _ ⟨j, rfl⟩; exact hR j)))

lemma Centers.geo (h : Centers x c) : geoCenter (Set.range x) = c := by
  obtain ⟨r, hr, hp⟩ := geoCenter_exists_sqRadius (Set.range_nonempty x) h.bdd
  have t := h.least _ r (fun i ↦ hr (x i) ⟨_, rfl⟩)
  have a := hp c r (by rintro _ ⟨j, rfl⟩; exact t j)
  rw [← dist_eq_zero, ← sq_eq_zero_iff]
  exact le_antisymm (by linarith) (sq_nonneg _)

end

lemma centers_slider [Zero X] [Nonempty X] [CAT0Cone X] [CompleteSpace X] [Nonempty I]
    {C L : X} {r : I → X}
    (s : ∀ i, Slider C L (x i) (r i)) (h : Centers r c) :
    Slider C L (geoCenter (Set.range x)) c := by
  have ht : Centers x (coneAdd c C) := by
    apply h.pull
    · intro i
      calc
        _ = dist (coneAdd c C) (coneAdd (r i) C) := by rw [← (s i).add, (s i).par.cancel]
        _ ≤ _ := by simpa using dist_coneAdd_le c C (r i) C
    · intro z
      exact ⟨coneAdd z L, fun i ↦ by
        rw [← (s i).add]
        simpa using dist_coneAdd_le z L (x i) L⟩
  have hp : ∀ i, ConeParallel C L (r i) := by
    intro i
    rw [← (s i).add]
    exact (s i).par.translate.symm
  have hc : ConeParallel C L c := by
    let ⟨i⟩ := ‹Nonempty I›
    rw [← h.geo]
    exact geoCenter_mem (Set.range_nonempty _) h.bdd (hp i).opp.parallel_cone.geoConvex
      (isClosed_parallel C L) (by rintro _ ⟨j, rfl⟩; exact hp j)
  rw [ht.geo]
  exact ⟨hc.translate.symm, hc.cancel⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Twin

/-!
# Gram partial precision

Identification of centers computed with *actual* shears, given two copies
of the model cube and some stagewise identities after adding a common
slope. This uses the CAT(0) geometry and ultralimit API.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Twin

open Langlands

open _root_.Filter Topology

variable {τ : Type*} {U : Ultrafilter τ}
    {A : τ → Type*} [∀ i, MetricSpace (A i)] [∀ i, Zero (A i)]
    {X : Type*} [MetricSpace X] [Zero X]
    {L : Type*} [CompleteLattice L] [Ranked L]

/-- Conditions for embedding the model on `L` into `X`. Even after
adding `σ` this embedding is isometric. -/
structure Display (B : Bass U A X) (σ : ∀ i, A i) (p : L → X) (r : L → ∀ i, A i) : Prop where
  finite (F : cube L) : F.1.FiniteStep
  rep (x) : B.rep (r x) (p x)
  pair (x y) : Tendsto (fun i ↦ pairing (r x i) (r y i)) U (𝓝 (rk (x ⊓ y)))
  joint (F G : cube L) :
    ∀ᶠ i in U, ∃ s, Plain s ∧ σ i ∈ s ∧
      (∀ t, r (F.1.ge t) i ∈ s) ∧ (∀ t, r (G.1.ge t) i ∈ s)

variable {B : Bass U A X} {σ : ∀ i, A i} {p : L → X} {r : L → ∀ i, A i}

private lemma pe {T : τ → Type*} [∀ i, Nonempty (T i)] {R : ∀ i, T i → Prop}
    (h : ∀ᶠ i in U, ∃ t, R i t) : ∃ f : ∀ i, T i, ∀ᶠ i in U, R i (f i) :=
  ⟨fun i ↦ Classical.epsilon (R i), h.mono fun _ ↦ Classical.epsilon_spec⟩

lemma Display.flat (h : Display B σ p r) (F G : cube L) :
    ∃ s : ∀ i, Set (A i), (∀ᶠ i in U, Plain (s i)) ∧ (∀ᶠ i in U, σ i ∈ s i) ∧
      (∀ t, p (F.1.ge t) ∈ B.hull s) ∧ (∀ t, p (G.1.ge t) ∈ B.hull s) := by
  obtain ⟨s,hs⟩ := pe (h.joint F G)
  exact ⟨s, hs.mono fun i hi ↦ hi.1, hs.mono fun i hi ↦ hi.2.1,
    fun t ↦ ⟨_, h.rep _, hs.mono fun i hi ↦ hi.2.2.1 t⟩,
    fun t ↦ ⟨_, h.rep _, hs.mono fun i hi ↦ hi.2.2.2 t⟩⟩

lemma Display.maps (h : Display B σ p r) : MapsCube p where
  finite := h.finite
  pair x y := tendsto_nhds_unique (B.pair (h.rep x) (h.rep y)) (h.pair x y)
  joint F G := by
    obtain ⟨s, hs, -, m⟩ := h.flat F G
    exact ⟨_, B.plain hs, m⟩

variable [CutOK L] [∀ i, CAT0Cone (A i)] [CAT0Cone X]

lemma Display.isometry (h : Display B σ p r) :
    Isometry (B.bump σ ∘ colorCube p) := by
  refine Isometry.of_dist_eq fun F G ↦ ?_
  obtain ⟨s, hs, hz, hf, hg⟩ := h.flat F G
  exact (B.bump_plain σ hs hz (h.maps.spec (B.plain hs) hf).2.1
    (h.maps.spec (B.plain hs) hg).2.1).trans (h.maps.isometry.dist_eq F G)

/-- `p₀` model (no chunks), `p` chunk model compatible with slope σ.
`u,v` the tags in the model (row spaces reading second copy and sheared
second copy). `l,g` actual flags. `c` model center.
`rot`: passing from model to actual is blockwise conjugacy preserving
the cuts used in `c`. `hl,hg`: brought to chunk model after translation,
typically via `Bass.bump_eq` and page calculations. -/
lemma echo {I : Type*} {u v : I → L} {c : cube L} {p₀ : L → X} {l g : I → X}
    (hd : Display B σ p r)
    (hp : MapsCube p₀)
    (hc : Centers (fun i ↦ interp (tag (u i)) (tag (v i)) (1/2)) c)
    (rot : ∀ i, ∃ f : X → X, Isometry f ∧ f 0 = 0 ∧
      (∀ t, f (p₀ (c.1.ge t)) = p₀ (c.1.ge t)) ∧
      f (p₀ (u i)) = l i ∧ f (p₀ (v i)) = g i)
    (hl : ∀ i, B.bump σ (l i) = B.bump σ (p (u i)))
    (hg : ∀ i, B.bump σ (g i) = B.bump σ (p (v i))) :
    Centers (fun i ↦ interp (l i) (g i) (1/2)) (colorCube p₀ c) := by
  apply (hc.map hd.isometry).pull
  · intro i
    obtain ⟨f, hf, h0, hfix, h1, h2⟩ := rot i
    rw [Function.comp_apply (f := B.bump σ ∘ colorCube p), hd.isometry.dist_eq,
      ← h1, ← h2, ← hf.interp, ← hp.color_tag, ← hp.color_tag (v i), ← hp.isometry.interp]
    exact le_of_eq (by
      nth_rw 1 [← hp.fixed (hf.coneContraction h0) hfix]
      rw [hf.dist_eq, hp.isometry.dist_eq])
  · intro z
    refine ⟨B.bump σ z, fun i ↦ ?_⟩
    obtain ⟨f, hf, -, -, h1, h2⟩ := rot i
    have L : B.bump σ (l i) = (B.bump σ ∘ colorCube p) (tag (u i)) :=
      (hl i).trans (by rw [Function.comp_apply, hd.maps.color_tag])
    have G : B.bump σ (g i) = (B.bump σ ∘ colorCube p) (tag (v i)) :=
      (hg i).trans (by rw [Function.comp_apply, hd.maps.color_tag])
    have he : dist (B.bump σ (l i)) (B.bump σ (g i)) = dist (l i) (g i) := by
      rw [L, G, hd.isometry.dist_eq, ← h1, ← h2, hf.dist_eq, ← hp.color_tag,
        ← hp.color_tag (v i), hp.isometry.dist_eq]
    rw [Function.comp_apply, hd.isometry.interp, ← L, ← G,
      ← map_interp_of_dist_eq (B.bump_le σ) he]
    exact B.bump_le σ _ _

end OAI.NumberTheory.Langlands.WeightMonodromy.Twin
