module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Plate
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Shear
public import OAI.NumberTheory.Langlands.EN.LowAll
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.PaintProof
import OAI.NumberTheory.Langlands.SensorFold
import OAI.NumberTheory.Langlands.EN.CapBasic
import OAI.NumberTheory.Langlands.EntropyGeoMetric

/-!
# Passing shear laws to the limit

For W3. Setup for approximation of windows by PL fees (`Exposure`)
and taps by polygon layouts (`Outlines`). Lens order and the low bound.
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open Langlands

open Plate MT Analysis.Langlands.Square _root_.Filter Topology Langlands.EN
open Langlands.Bose (Body Band)

/-- Approximation in a fixed closed radial interval. -/
structure Exposure (q : ℕ) (b : ℝ) (f : Image) (F : ℕ → ℂ → ℝ) : Prop where
  mask : Mask f (interval q b)
  band (n : ℕ) : Valid q b (F n)
  bound : ∃ M : ℝ, ∀ n v, F n v ≤ M * D v
  tends : ∀ᵐ x ∂rays, Tendsto (fun n => shadow (F n) x) atTop (𝓝 (f x))

namespace Exposure

variable {q : ℕ} {b : ℝ} {f : Image} {F : ℕ → ℂ → ℝ}

lemma paint (hq : 0 < q) (hf : Mask f (interval q b)) : Exposure q b f (paint f) :=
  let p := hf.toFrame.paint_ok
  ⟨hf, fun n => by simpa only [exp_edge hq] using p.band hf.band n, p.bound, p.tends⟩

lemma top (h : Exposure q b f F) :
    ∃ M, ∀ n, TopLE (shadow (F n)) M := by
  obtain ⟨M, hm⟩ := h.bound
  refine ⟨M, fun n => ?_⟩
  filter_upwards [D_coord_ae] with x hx
  exact (div_le_iff₀ (radius_pos x)).mpr ((hm n (coord x)).trans_eq (by rw [hx]))

lemma clip (h : Exposure q b f F) (G : ℕ → ℂ → ℝ)
    (pl : ∀ n, IsPL (G n)) (nn : ∀ n v, 0 ≤ G n v)
    (le : ∀ᵐ x ∂rays, ∃ t, f x ≤ t ∧ Tendsto (fun n => shadow (G n) x) atTop (𝓝 t)) :
    Exposure q b f (fun n v => min (F n v) (G n v)) where
  mask := h.mask
  band n := (h.band n).thin ((h.band n).pl.min (pl n))
    (fun v => ⟨le_min ((h.band n).nonneg v) (nn n v), min_le_left ..⟩)
  bound :=
    let ⟨_,hm⟩ := h.bound
    ⟨_,fun n v => (min_le_left ..).trans (hm n v)⟩
  tends := by
    filter_upwards [h.tends, le] with x hx ⟨_, ht, hg⟩
    simpa only [shadow, min_div_div_right (radius_pos x).le, min_eq_left ht] using hx.min hg

end Exposure

/-- Approximation after warming by n. -/
structure Outlines (u : Profile) (B : ℕ → Body) : Prop where
  tap : IsTap u
  bound : ∃ c, ∀ n : ℕ, ∀ a ∈ arc, |outline (B n) n a| ≤ c
  tends : ∀ᵐ a ∂ω, Tendsto (fun n => outline (B n) n a) atTop (𝓝 (u a))

namespace Outlines

variable {u v : Profile} {B C : ℕ → Body}

lemma sketch (hu : IsTap u) : Outlines u (sketch u) := by
  have p := Good.approx (p := (⟨u,0⟩ : Plate Empty)) (b := 0) (q := 1)
    ⟨hu, fun i => i.elim⟩ (fun _ => Nat.one_pos)
  exact ⟨hu, p.tb, p.tc⟩

lemma enlarge (hb : Outlines u B) (hc : Outlines v C) (h : v ≤ᵐ[ω] u) :
    Outlines u (fun n => B n ⊔ C n) := by
  have e (n : ℕ) (a) :
      outline (B n ⊔ C n) n a = max (outline (B n) n a) (outline (C n) n a) := by
    simp only [outline, Body.sup_apply, max_sub_sub_right]
  refine ⟨hb.tap, ?_, ?_⟩
  · obtain ⟨b,hb⟩ := hb.bound
    obtain ⟨c,hc⟩ := hc.bound
    refine ⟨max b c,fun n a ha => ?_⟩
    rw [e]
    rcases max_choice (outline (B n) n a) (outline (C n) n a) with e|e
    · exact e.symm ▸ (hb n a ha).trans (le_max_left ..)
    · exact e.symm ▸ (hc n a ha).trans (le_max_right ..)
  · filter_upwards [hb.tends, hc.tends, h] with a x y ha
    simp_rw [e]
    simpa only [max_eq_left ha] using x.max y

lemma square : Outlines 0 (fun n => Body.square n) := by
  have e (n : ℕ) (a) (ha : a ∈ arc) : outline (Body.square n) n a = 0 := by
    simp [outline, Body.square_apply _ (Nat.cast_nonneg n), D_dir ha]
  refine ⟨.const _, ⟨0, fun n a ha => by simp [e n a ha]⟩, ?_⟩
  filter_upwards [ae_arc] with a ha
  exact tendsto_const_nhds.congr (fun n => (e n a ha).symm)

end Outlines

lemma emit_limit_ray {G : Geo finiteKit} {X : Lab finiteKit} {A : ALab finiteKit}
    {w : X.Map A.lab} {x : ℕ → State G X} {y : ℕ → State G A.lab}
    {a b} (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b))
    (h : ∀ n, Emit A w (x n) (y n)) : Emit A w a b :=
  tendsto_nhds_unique (((hx.tens hy).pushState _).congr h) (hx.tens hy)

lemma square_ray {t : ℝ} (ht : 0 ≤ t) : Realized 0 t (Body.square t) :=
  fun _ ha => by simp [Body.square_apply _ ht, D_dir ha]

namespace Input

variable {K : Type} [Field K] {T : Thermal K} {G : Geo finiteKit}

private lemma vac (X : Lab finiteKit) : T.Fresh 2 (0 : T.Tag → Empty → X → K) :=
  fun _ _ => .empty

variable [PictureAPI] (C : Input T G)
  (X : Lab finiteKit) (A : ALab finiteKit)
  {q : ℕ} {y : T.Tag → X → K}

lemma realize_lens {u} (hu : IsTap u) {t B} (hB : Realized u t B) :
    warm (C.lens X u) t = C.showPanel (T.body X B) := by
  rw [← T.sensor_zero _ _ (0 : T.Tag → Empty → X → K)]
  exact C.pictureLaw.realized X (vac _) hu hB (fun i => i.elim) (fun i => i.elim)

lemma realize_outline (B : Body) (t : ℝ) :
    warm (C.lens X (outline B t)) t = C.showPanel (T.body X B) :=
  C.realize_lens X (outline_isTap ..) (outline_realized _ _)

lemma realize_ray (hy : T.Slot q y) {a f} (hf : Band a (q*a) f)
    {t} (ht : 0 ≤ t) :
    warm (C.ray X 0 (shadow f) y) t = C.showPanel (T.sensorOne X (Body.square t) f y) :=
  C.pictureLaw.realized X hy (.const _) (square_ray ht) (fun _ => ⟨_,hf⟩) (fun _ => .rfl)

lemma outlines_limit {u B} (h : Outlines u B) :
    Tendsto (fun n => C.lens X (outline (B n) n)) atTop (𝓝 (C.lens X u)) :=
  C.pictureLaw.tends X (vac _) h.tap (fun _ => outline_isTap ..) h.bound h.tends
    (fun i => i.elim) (fun i => i.elim) (fun i => i.elim)

lemma exposure_limit (hy : T.Slot q y) {b f F} (h : Exposure q b f F) :
    Tendsto (fun n => C.ray X 0 (shadow (F n)) y) atTop (𝓝 (C.ray X 0 f y)) :=
  C.pictureLaw.tends X hy (.const 0) (fun _ => .const 0) ⟨0, by simp⟩
    (Eventually.of_forall fun _ => tendsto_const_nhds)
    (fun _ => ⟨_, interval_narrow q b, h.mask,
      fun n => mask_of_valid (hy.q_pos ()) (h.band n) .rfl⟩)
    (fun _ => h.top) (fun _ => h.tends)

variable [SensorAPI] [ThreadAPI] [Bose.ReadAPI]

theorem lens_order {u v} (hu : IsTap u) (hv : IsTap v) (h : v ≤ᵐ[ω] u) :
    Emits A (C.lens A.lab u) (C.lens A.lab v) := by
  have b := Outlines.sketch hv
  refine emit_limit_ray (C.outlines_limit _ ((Outlines.sketch hu).enlarge b h))
    (C.outlines_limit _ b) fun n => ?_
  rw [← emit_warm_iff n, realize_outline, realize_outline]
  exact C.emit_body _ _ (fun _ => by simp)

theorem low_ray [Bose.ChordAPI] (hy : T.Slot q y)
    {I g} (hn : Narrow (Real.log q) I) (hg : Mask g I) :
    LowAll (C.ray X 0 g y) 0 := by
  obtain ⟨_, hb⟩ := interval_exists hn
  have p := Exposure.paint (hy.q_pos ()) (hg.widen hb)
  intro U w
  rw [Low, anchor_zero, ← C.pictureLaw.lens_zero]
  refine emit_limit_ray (C.exposure_limit _ hy p) tendsto_const_nhds fun n => ?_
  rw [← emit_warm_iff 0, C.realize_ray _ hy (p.band n) le_rfl,
    C.realize_lens _ (u := 0) (.const _) (square_ray le_rfl)]
  exact C.emit_low _ _ _ hy (p.band n)

end Input
end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
