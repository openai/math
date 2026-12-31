module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Exposure
public import OAI.NumberTheory.Langlands.FoldMetric
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Optic
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.PaintProof
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Slide
import OAI.NumberTheory.Langlands.EN.CapBasic
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# Scalar exposure transfer

Ceiling, braid, and bend under passage to measurable windows (W3).
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open Langlands

open Plate MT Analysis.Langlands.Square _root_.Filter Topology Langlands.EN
open Langlands.Bose (Body Band)

namespace Input

variable [Bose.ReadAPI] [Bose.ChordAPI] [SensorAPI] [PictureAPI] [ThreadAPI]
  {K : Type} [NormedField K] {T : Thermal K} {G : Geo finiteKit}
  (C : Input T G) (cal : T.Calibrated)
  (X : L) (A : AL)

include cal

/-- Approximate lens by outlines dominating the baseline, clipping
the painted window fee. -/
theorem ceiling_ray {q y} (hy : T.Slot q y)
    {I f} (hn : Narrow (Real.log q) I) (hf : Mask f I)
    {d} (hd : EnergyLE f d)
    {u} (hu : IsTap u) (h₀ : ∀ᵐ a ∂ω, 0 ≤ u a)
    (h : ∀ᵐ x ∂rays, f x ≤ u x.1)
    (carry : ∀ i, ∀ a b : A, ‖y i (a+b) - y i a - y i b‖ ≤ Real.exp (-d)) :
    Emits A (C.lens A.lab u) (C.ray A.lab 0 f y) := by
  let B (n : ℕ) := sketch u n ⊔ Body.square n
  have hb : Outlines u B := (Outlines.sketch hu).enlarge .square h₀
  obtain ⟨b, hi⟩ := interval_exists hn
  let U (n : ℕ) (v) := B n v - Body.square n v
  have p : Exposure q b f (fun n v => min (paint f n v) (U n v)) := by
    refine (Exposure.paint (hy.q_pos ()) (hf.widen hi)).clip U
      (fun n => (B n).isPL.sub (Body.square n).isPL)
      (fun _ _ => sub_nonneg.mpr (by simp [B])) ?_
    filter_upwards [h, qm_fst.ae hb.tends, D_coord_ae] with x hx ht he
    refine ⟨_, hx, ht.congr fun n => ?_⟩
    dsimp only [shadow, outline, U]
    rw [Body.square_apply _ (Nat.cast_nonneg n), he, coord, Body.smul _ _ (radius_pos x).le,
      eq_div_iff (radius_pos x).ne']
    ring
  refine emit_limit_ray (C.outlines_limit _ hb) (C.exposure_limit _ hy p) fun n => ?_
  rw [← emit_warm_iff n, realize_outline, C.realize_ray _ hy (p.band n) (Nat.cast_nonneg n)]
  exact C.emit_ceiling cal A hy (p.band n)
    (fun v => (min_le_left ..).trans (hf.toFrame.paint_ok.energy hd n v))
    (fun _ => le_sub_iff_add_le'.mp (min_le_right ..)) carry

theorem braid_ray (w : X → A)
    {q y q' z} (hy : T.Slot q y) (hz : T.Slot q' z)
    {I} (hn : Narrow (Real.log q) I) (hn' : Narrow (Real.log q') I)
    {f g} (hf : Mask f I) (hg : Mask g I)
    {d} (hd : EnergyLE f d)
    {k} (hk : 0 ≤ k) (c : K) (hc : ‖c‖ = Real.exp (-k))
    (carry : ∀ i x a, ‖z i (a + w x) - z i a - c * y i x‖ ≤ Real.exp (-d))
    {s} (hs : 0 ≤ s)
    (h : ∀ᵐ x ∂rays, f x ≤ g x + s + k / radius x) :
    Emit A ⟨w,True.intro⟩ (warm (C.ray X 0 g y) s) (C.ray A.lab 0 f z) := by
  obtain ⟨_, h₁⟩ := interval_exists hn
  obtain ⟨b, h₂⟩ := interval_exists hn'
  have src := Exposure.paint (hy.q_pos ()) (hg.widen h₁)
  let U (n : ℕ) (v) := Body.square s v + paint g n v + k
  have p : Exposure q' b f (fun n v => min (paint f n v) (U n v)) := by
    refine (Exposure.paint (hz.q_pos ()) (hf.widen h₂)).clip U
      (fun n => ((Body.square s).isPL.add (src.band n).pl).add (.const _))
      (fun n v => add_nonneg
        (add_nonneg ((Body.square s).nonneg v) ((src.band n).nonneg v)) hk) ?_
    filter_upwards [h, src.tends, D_coord_ae] with x hx ht he
    refine ⟨_, hx, ((ht.add_const s).add_const _).congr fun n => ?_⟩
    simp only [shadow, U, Body.square_apply _ hs, he, add_div,
      mul_div_cancel_right₀ _ (radius_pos x).ne']
    rw [add_comm _ s]
  refine emit_limit_ray ((C.exposure_limit _ hy src).warm tendsto_const_nhds)
    (C.exposure_limit _ hz p) fun n => ?_
  rw [C.realize_ray _ hy (src.band n) hs]
  have e := C.realize_ray A.lab hz (p.band n) le_rfl
  rw [warm_zero, Body.square_zero] at e
  rw [e]
  exact C.emit_braid cal A hz (p.band n)
    (fun v => (min_le_left ..).trans (hf.toFrame.paint_ok.energy hd n v))
    _ hy (src.band n) c hc.le
    (fun v => (Body.zero_apply v).le.trans (Body.nonneg ..))
    (fun v => by rw [Body.zero_apply, zero_add]; exact min_le_right ..) carry

end Input

private lemma common {q r : ℕ} {I}
    (hq : Narrow (Real.log q) I) (hr : Narrow (Real.log r) I) :
    ∃ b, I ⊆ interval q b ∧ I ⊆ interval r b := by
  have m {q r : ℕ} {b} (h : Real.log q ≤ Real.log r) :
      interval q b ⊆ interval r b :=
    Set.Icc_subset_Icc_left (sub_le_sub_left h _)
  rcases le_total (Real.log q) (Real.log r) with h|h
  · obtain ⟨_,b⟩ := interval_exists hq
    exact ⟨_, b, b.trans (m h)⟩
  · obtain ⟨_,b⟩ := interval_exists hr
    exact ⟨_, b.trans (m h), b⟩

private lemma masks {I f} (hf : Mask f I) {k} (hk : 0 ≤ k) :
    let g := (1/2 : ℝ) • fade k f
    Mask g I ∧ Mask (f-g) I := by
  intro g
  have hg : Frame g := (hf.toFrame.fade hk).smul (by norm_num)
  have h : g ≤ᵐ[rays] f := by
    filter_upwards [hf.toFrame.fade_le hk, hf.nonneg] with x hx hn
    change 1/2 * fade k f x ≤ _
    linarith
  exact ⟨hf.of_le hg.meas hg.nonneg h, hf.of_le (hf.toFrame.meas.sub hg.meas)
    (h.mono fun _ hx => sub_nonneg.mpr hx) (hg.nonneg.mono fun _ => sub_le_self _)⟩

variable {K : Type} [NormedField K] {T : Thermal K} {G : Geo finiteKit}

private lemma half_shadow {X : L} {A : AL} (F : Fold T X A) (x : Xi) :
    shadow F.half x = 1/2 * fade F.k (shadow F.f) x := by
  rw [shadow, Fold.half, div_right_comm, ← max_div_div_right (radius_pos x).le,
    zero_div, sub_div, fade, shadow]
  ring

namespace Input

variable [PictureAPI] (C : Input T G)

private lemma endpoint {X : L} {A : AL} (F : Fold T X A) :
    F.arm C 1 = (0 : State G X) ⊗ₑ C.ray A.lab 0 (shadow F.f) F.z := by
  have e : C.ray X 0 0 F.y = 0 :=
    (C.pictureLaw.zero X (p := 0) (.const _) F.hy).trans (C.pictureLaw.lens_zero _)
  rw [Fold.arm, F.lo_one, F.hi_one, show shadow 0 = 0 by ext; simp [shadow], e]

theorem bend_ray [Bose.ReadAPI] [Bose.ChordAPI] [Bose.BetaAPI] [Tensor.SheetAPI] [SensorAPI]
    (cal : T.Calibrated) (X : L) (A : AL) (w : X → A)
    {q y q' z} (hy : T.Slot q y) (hz : T.Slot q' z)
    {I} (hn : Narrow (Real.log q) I) (hn' : Narrow (Real.log q') I)
    {f} (hf : Mask f I)
    {d} (hd : EnergyLE f d)
    {k} (hk : 0 ≤ k) (c : K) (hc : ‖c‖ = Real.exp (-k))
    (carry : ∀ i x a, ‖z i (a + w x) - z i a - c * y i x‖ ≤ Real.exp (-d)) :
    let H := (1/2 : ℝ) • fade k f
    let e := shear A (⟨w,True.intro⟩ : Lab.Map X A.lab)
    let p := (0 : State G X) ⊗ₑ C.ray A.lab 0 f z
    interp p (push e.symm p) (1/2) =
      C.ray X 0 H y ⊗ₑ C.ray A.lab 0 (f-H) z := by
  intro H e p
  obtain ⟨b, hyb, hzb⟩ := common hn hn'
  have ey := Exposure.paint (hy.q_pos ()) (hf.widen hyb)
  have ez := Exposure.paint (hz.q_pos ()) (hf.widen hzb)
  let F (n : ℕ) : Fold T X A := ⟨cal, ⟨w,True.intro⟩, q, q', y, z, hy, hz, k, c, hk, hc,
    d, carry, paint f n, _, ey.band n, ez.band n, hf.toFrame.paint_ok.energy hd n⟩
  have h0 : |(0:ℝ)| ≤ 1 := by norm_num
  obtain ⟨M,hm⟩ := ey.bound
  have lo : Exposure q b H (fun n => (F n).lo 0) := by
    refine ⟨(masks hf hk).1.widen hyb, fun n => (F n).lo_band h0,
      ⟨M, fun n v => ((F n).lo_le (by norm_num) v).trans (hm n v)⟩, ?_⟩
    filter_upwards [ey.tends] with x hx
    simp_rw [Fold.lo_zero, half_shadow]
    exact ((hx.sub_const (k / radius x)).max tendsto_const_nhds).const_mul _
  have hi : Exposure q' b (f-H) (fun n => (F n).hi 0) := by
    refine ⟨(masks hf hk).2.widen hzb, fun n => (F n).hi_band h0,
      ⟨M, fun n v => ((F n).hi_le (by norm_num) v).trans (hm n v)⟩, ?_⟩
    filter_upwards [ey.tends, lo.tends] with x hx hl
    exact (hx.sub hl).congr fun n => (sub_div _ _ _).symm
  have endpt : Tendsto (fun n => (F n).arm C 1) atTop (𝓝 p) := by
    simp_rw [endpoint]
    exact tendsto_const_nhds.tens (C.exposure_limit _ hz ez)
  apply tendsto_nhds_unique
    (endpt.interp (endpt.pushState e.symm) tendsto_const_nhds)
  exact ((C.exposure_limit X hy lo).tens (C.exposure_limit A.lab hz hi)).congr
    fun n => ((F n).midpoint C).symm

end Input
end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
