module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Surfaces
import OAI.NumberTheory.Transcendence.Arcs.Surface.GeometryPaths
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# Local Lipschitz bounds (`Pitch`)

Helper API. CurvePeriods local-to-global by the patch lemma from Arcs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open Topology Filter Set MeasureTheory
open scoped UpperHalfPlane ENNReal ContDiff Manifold

section Tilt

variable {A B X Y : Type*} {l : Filter A} {a b c : A → ℝ} {K L : ℝ}

/-- Local sharp inequality with constant K: for any larger constant C,
eventually the first quantity is at most C times the second.
Used especially in the slope calculus at a point. -/
def Tilt (l : Filter A) (a b : A → ℝ) (K : ℝ) : Prop :=
  ∀ C > K, ∀ᶠ x in l, a x ≤ C * b x

theorem Tilt.mono (h : Tilt l a b K) (hk : K ≤ L) : Tilt l a b L :=
  fun _ e => h _ (hk.trans_lt e)

theorem Tilt.comp {m : Filter B} (h : Tilt l a b K)
    {p : B → A} (hp : Tendsto p m l) :
    Tilt m (fun y => a (p y)) (fun y => b (p y)) K :=
  fun _ e => hp.eventually (h _ e)

theorem Tilt.weaken (h : Tilt l b c K) (hle : ∀ᶠ x in l, a x ≤ b x) :
    Tilt l a c K :=
  fun _ e => (hle.and (h _ e)).mono fun _ h => h.1.trans h.2

theorem Tilt.congr (h : Tilt l a b K) {a' b'} (ha : a =ᶠ[l] a') (hb : b =ᶠ[l] b') :
    Tilt l a' b' K := by
  intro C e
  filter_upwards [h _ e, ha, hb]
  grind

theorem Tilt.nonneg (h : Tilt l a b K) (ha : ∀ᶠ x in l, 0 ≤ a x)
    (hb : ∃ᶠ x in l, 0 < b x) :
    0 ≤ K := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro C e
  obtain ⟨x,hx,h0,hle⟩ := (hb.and_eventually (ha.and (h C e))).exists
  exact nonneg_of_mul_nonneg_left (h0.trans hle) hx

theorem Tilt.of_le (h : ∀ᶠ x in l, a x ≤ K * b x) (hb : ∀ x, 0 ≤ b x) :
    Tilt l a b K :=
  fun _ e => h.mono fun x h => h.trans (mul_le_mul_of_nonneg_right e.le (hb x))

theorem Tilt.refl (ha : ∀ x, 0 ≤ a x) : Tilt l a a 1 :=
  Tilt.of_le (by simp) ha

theorem Tilt.trans (h : Tilt l a b K) (g : Tilt l b c L) (hk : 0 ≤ K) :
    Tilt l a c (K * L) := by
  intro C e
  obtain ⟨R,hr,hR⟩ : ∃ R > K, R * L < C :=
    (Eventually.and self_mem_nhdsWithin ((continuousWithinAt_id.mul continuousWithinAt_const).eventually
      (gt_mem_nhds e)) : ∀ᶠ R in 𝓝[>] K, K < R ∧ R * L < C).exists
  have r := hk.trans_lt hr
  filter_upwards [h _ hr, g (C / R) (by rwa [gt_iff_lt, lt_div_iff₀ r, mul_comm])] with x hx gx
  have := hx.trans (mul_le_mul_of_nonneg_left gx r.le)
  rwa [← mul_assoc, mul_div_cancel₀ _ r.ne'] at this

end Tilt

section Pitch

open scoped NNReal

variable {A B X Y : Type*} [PseudoMetricSpace A] [PseudoMetricSpace X] [PseudoMetricSpace Y]
  {f : A → X} {g : X → Y} {x : A} {K L : ℝ}

abbrev Pitch (f : A → X) (x : A) (K : ℝ) : Prop :=
  Tilt (𝓝 (x,x)) (fun p => dist (f p.1) (f p.2)) (fun p => dist p.1 p.2) K

theorem pitch_of_lipschitzOnWith {s : Set A} {C : ℝ≥0}
    (h : LipschitzOnWith C f s) (hs : s ∈ 𝓝 x) :
    Pitch f x C := by
  refine Tilt.of_le ?_ (fun _ => dist_nonneg)
  rw [nhds_prod_eq]
  exact (tendsto_fst.eventually (eventually_mem_set.mpr hs) |>.and
    (tendsto_snd.eventually (eventually_mem_set.mpr hs))).mono fun _ he =>
      h.dist_le_mul _ he.1 _ he.2

theorem Pitch.lip (h : Pitch f x K) {C : ℝ≥0} (hC : K < C) :
    ∃ s ∈ 𝓝 x, LipschitzOnWith C f s := by
  have t := h _ hC
  rw [nhds_prod_eq] at t
  obtain ⟨s,hs,hs'⟩ := mem_prod_self_iff.mp t
  exact ⟨s, hs, LipschitzOnWith.of_dist_le_mul fun a ha b hb => hs' (a := (a,b)) ⟨ha,hb⟩⟩

theorem Pitch.exists_lip (h : Pitch f x K) : ∃ C, ∃ s ∈ 𝓝 x, LipschitzOnWith C f s := by
  obtain ⟨C,hC⟩ := exists_nat_gt K
  exact ⟨C, h.lip (by simpa)⟩

theorem Pitch.continuousAt (h : Pitch f x K) : ContinuousAt f x := by
  obtain ⟨C,s,hs,hf⟩ := h.exists_lip
  exact hf.continuousOn.continuousAt hs

theorem Pitch.chain (hg : Pitch g (f x) K) (hf : Pitch f x L) (hk : 0 ≤ K) :
    Pitch (g ∘ f) x (K * L) :=
  (hg.comp (hf.continuousAt.prodMap_nhds hf.continuousAt)).trans hf hk

theorem Pitch.of_eq {f' : A → X} (h : Pitch f x K) (he : f =ᶠ[𝓝 x] f') : Pitch f' x K :=
  h.congr (by
    rw [nhds_prod_eq]
    filter_upwards [tendsto_fst.eventually he, tendsto_snd.eventually he]
    simp +contextual) .rfl

theorem pitch_const (c : X) (x : A) : Pitch (fun _ => c) x 0 :=
  Tilt.of_le (by simp) (fun _ => dist_nonneg)

theorem pitch_nonneg [MetricSpace B] {f : B → X} {z : B} [(𝓝[≠] z).NeBot]
    (h : Pitch f z K) : 0 ≤ K :=
  (h.comp (tendsto_id.prodMk_nhds tendsto_const_nhds |>.mono_left nhdsWithin_le_nhds)).nonneg
    (Eventually.of_forall fun _ => dist_nonneg)
    (((eventually_mem_nhdsWithin (a := z) (s := {z}ᶜ)).mono fun _ h => dist_pos.mpr h).frequently)

theorem pitch_of_strict {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {f : 𝕜 → E} {v : E} {x} (h : HasStrictDerivAt f v x) :
    Pitch f x ‖v‖ := by
  intro C hC
  obtain ⟨s,hs,hL⟩ :=
    h.hasStrictFDerivAt.exists_lipschitzOnWith_of_nnnorm_lt
      (K := (⟨C, (norm_nonneg _).trans hC.le⟩ : ℝ≥0)) (by simp; exact hC)
  rw [nhds_prod_eq]
  filter_upwards [tendsto_fst.eventually (eventually_mem_set.mpr hs),
    tendsto_snd.eventually (eventually_mem_set.mpr hs)] with p hp hq
  exact hL.dist_le_mul _ hp _ hq

/-- CurvePeriods Lipschitz bound on a segment from pointwise local bounds. -/
theorem dist_le_of_pointed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) {f : E → X}
    (h : ∀ x ∈ s, Tilt (𝓝 x) (fun y => dist (f x) (f y)) (fun y => dist x y) K)
    {a b} (ha : a ∈ s) (hb : b ∈ s) :
    dist (f a) (f b) ≤ K * dist a b := by
  refine le_of_tendsto_of_tendsto tendsto_const_nhds
    ((tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi K) tendsto_id).mul_const (dist a b)) ?_
  filter_upwards [self_mem_nhdsWithin] with C hC
  let p (t : unitInterval) := AffineMap.lineMap a b (t : ℝ)
  have pc : Continuous p := by fun_prop
  have he := Arcs.Surface.GeometryProof.patch (f ∘ p) (C * dist a b) (by
    intro t
    filter_upwards [(pc.tendsto t).eventually
      (h (p t) (hs.lineMap_mem ha hb t.property) C hC)] with u hu
    change dist (f (p t)) (f (p u)) ≤ _
    exact hu.trans (le_of_eq (by
      dsimp [p]
      rw [dist_lineMap_lineMap, ← Subtype.dist_eq]
      ring))) 0 1
  simpa [p, Subtype.dist_eq] using he

theorem dist_le_of_pitch {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) {f : E → X}
    (h : ∀ x ∈ s, Pitch f x K) {a b} (ha : a ∈ s) (hb : b ∈ s) :
    dist (f a) (f b) ≤ K * dist a b :=
  dist_le_of_pointed hs
    (fun _ hx => (h _ hx).comp (tendsto_const_nhds.prodMk_nhds tendsto_id)) ha hb

end Pitch

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
