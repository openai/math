module
import OAI.NumberTheory.Langlands.SensorTransform
import OAI.NumberTheory.Langlands.EN.GeoBasic
import OAI.NumberTheory.Langlands.CAT0Basic

public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Dock
public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Combo
public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Blade.PulseBand
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.SensorAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Input.PictureFlat

/-!
# Pad midpoint

Use the paid connector identity to obtain an isometry triangle with two split
vertices, alternative vertex the mixed pulse. Its split partner is on the
ordinary picture-flat triangle, so we get the midpoint.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

open Bose Tensor Thread EN Analysis.Langlands.Square

private lemma labels_prod {K A B : Type} [Field K] [Finite A] [Finite B] (s : Finset Space) :
    labels (K := K) s (@id (A × B)) = labels s Prod.fst * labels s Prod.snd := by
  exact labels_pair s Prod.fst Prod.snd

namespace Combo

variable {G : Geo finiteKit} {A B : Lab finiteKit}
variable (c : Combo G A B) (b : Blade) {q : ℕ}

local notation "sq" => Body.square

def turn (t H : ℝ) : Panel c.T (A.prod B) :=
  c.T.sensorOne (A.prod B) (sq H) (t • b.pulse) c.mix

def split (t s H : ℝ) : Panel c.T (A.prod B) :=
  (c.T.sensorOne A (sq H) (t • b.pulse) c.y).prod (c.T.body B (sq (H+s)))

lemma turn_fund (t H : ℝ) : (c.turn b t H).fund = (c.split b t 0 H).fund := by
  rw [turn, Thermal.sensorOne_fund]
  unfold split Panel.prod Thermal.body
  dsimp only
  rw [Thermal.sensorOne_fund, add_zero, show logCard (A.prod B) = _ from logCard_prod A B]
  ring

lemma pulse_cover {t s H : ℝ} (ht : 0 ≤ t) (hs : t ≤ s) (hH : 0 < H) (z : ℂ) :
    sq H z + (t • b.pulse) z ≤ sq (H+s) z := by
  rw [Body.square_apply _ hH.le, Body.square_apply _ (by linarith), add_mul]
  gcongr
  exact mul_le_mul hs (b.pulse_le z) (b.pulse_nonneg z) (ht.trans hs)

lemma turn_net [DockAPI] (h : c.Hit q)
    {t t' s H : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') (hs : t' ≤ s) (hH : 0 < H)
    (J i w) :
    (c.turn b t H).net (c.split b t' s H) J i w =
    (c.split b t 0 H).net (c.split b t' s H) J i w := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  let : Fintype (A.prod B) := inferInstanceAs (Fintype (A × B))
  let d : Dock c.K A B := {
    p := c.T.p i w
    τ := c.T.τ i w
    law := c.T.law i w
    side := c.T.side i w
    b := i.b
    pos := i.b_pos
    T := i.s * J
    y := c.y (c.T.tag i w)
    z := c.z (c.T.tag i w)
    B := sq H
    f := fun z => sq H z + (t • b.pulse) z
    g := fun z => sq H z + (t' • b.pulse) z
    q := q
    a := b.a
    hy := h.2 i w
    hz := c.sz i w
    hf := (b.band h.1 ht).inBand _
    hg := (b.band h.1 ht').inBand _
  }

  rw [Panel.net, Panel.net, turn_fund]
  apply congrArg (· - _)
  rw [Panel.bill_eq, Panel.bill_eq, turn, Thermal.sensorOne_draw]
  rw [show labels (K := c.K) (sq H).base (@id (A.prod B)) = _ from
    labels_prod (A := A) (B := B) _]
  simp only [split, Panel.draw_prod_outer, add_zero, Thermal.sensorOne_draw]
  have he := DockAPI.identity d hH (show 0 < H+s by linarith) ht rfl
    (pulse_cover b ht le_rfl hH) (pulse_cover b ht' hs hH)
  unfold Dock.mix Dock.bare Dock.split at he
  dsimp only [d] at he
  dsimp only [Thermal.body, mix]
  exact he

open _root_.Filter Topology

private lemma net_dist [SensorAPI] {M : Model c.T} {x y z : Panel c.T (A.prod B)}
    (hx : x.Valid M) (hy : y.Valid M) (hz : z.Valid M)
    (h : ∀ J i w, x.net z J i w ≤ y.net z J i w) :
    dist (x.pt M) (z.pt M) ^ 2 ≤ dist (y.pt M) (z.pt M) ^ 2 := by
  have a := M.sensorLaw.convex hx hz hy hz hy hz
    (D := 0) zero_le_one le_rfl (add_zero _)
  simp only [one_mul, zero_mul, add_zero, zero_add, EReal.coe_one, EReal.coe_zero] at a
  apply a
  intro ε hε
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with J hJ
  exact .of_forall fun i w => (h J i w).trans (le_add_of_nonneg_right (by
    have := i.s_pos
    positivity))

open MT

private lemma zero_tap : IsTap 0 := .const 0

private lemma sq_ok : ∀ᶠ H in atTop, Realized 0 H (sq H) := by
  filter_upwards [eventually_ge_atTop 0] with H h
  intro a ha
  rw [Body.square_apply _ h, D_dir ha, mul_one, Pi.zero_apply, zero_add]

variable [PictureAPI]

lemma turn_film {t : ℝ} (ht : 0 ≤ t) : c.input.Film (c.pair b t) (c.turn b t) := by
  obtain ⟨q, hq, h⟩ := c.joint
  have r : Realized 0 0 0 := by intro a _; simp
  have u := c.input.pictureLaw.realized _ h zero_tap r
    (fun _ => ⟨_, b.band hq ht⟩) (fun _ => .refl _ _)
  rw [warm_zero] at u
  unfold pair turn Thermal.sensorOne mix
  rw [← u]
  exact c.input.pictureLaw.film _ h zero_tap sq_ok
    (fun _ => ⟨_, b.band hq ht⟩) (fun _ => .refl _ _)

lemma still_film (h : c.Hit q) {t : ℝ} (ht : 0 ≤ t) :
    c.input.Film (c.still (shadow b.pulse) t)
      (fun H => c.T.sensorOne A (sq H) (t • b.pulse) c.y) := by
  apply c.input.pictureLaw.film _ h.2 zero_tap sq_ok (fun _ => ⟨_, b.band h.1 ht⟩)
  intro
  exact .of_forall fun x => (mul_div_assoc _ _ _)

def sep (t s : ℝ) : State G (A.prod B) :=
  c.still (shadow b.pulse) t ⊗ₑ anchor G B s

lemma sep_film (h : c.Hit q) {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    c.input.Film (c.sep b t s) (c.split b t s) := by
  unfold sep split
  refine c.input.pictureLaw.film_prod (c.still_film b h ht) ?_
  have e : c.T.Fresh 1 (0 : c.T.Tag → Empty → B → c.K) := fun _ _ => .empty
  have w := c.input.pictureLaw.warm_picture B zero_tap e (g := 0) (fun i => i.elim) s
  rw [c.input.picture_origin e, zero_warm] at w
  simp only [Pi.zero_apply, zero_add] at w
  rw [w]
  have r : ∀ᶠ H in atTop, Realized (fun _ => s) H (sq (H+s)) := by
    filter_upwards [eventually_ge_atTop (-s)] with H hH
    intro a ha
    rw [Body.square_apply _ (by linarith), D_dir ha, mul_one, add_comm]
  simpa only [Thermal.sensor_zero] using
    c.input.pictureLaw.film B e (.const s) r (f := fun _ => 0) (g := 0)
      (fun i => i.elim) (fun i => i.elim)

lemma sep_zero (h : c.Hit q) (s : ℝ) :
    c.sep b 0 s = 0 ⊗ₑ anchor G B s := by
  rw [sep, still, zero_smul, c.input.ray_origin h.2]

variable [SensorAPI]

def credit (b : Blade) := (∫ z, b.pulse z ^ 2 ∂slice) / area

lemma sep_dist (h : c.Hit q) {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') (s s' : ℝ) :
    dist (c.sep b t s) (c.sep b t' s') ^ 2 =
      (t-t')^2 * credit b + (s-s')^2 * rate G B := by
  rw [sep, sep, dist_tens_sq]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine tendsto_nhds_unique (c.input.pictureLaw.film_metric
      (c.still_film b h ht) (c.still_film b h ht')) ?_
    apply tendsto_const_nhds.congr'
    refine .of_forall fun H => ?_
    dsimp only
    rw [c.input.M.sensorLaw.metricOne _ h.2 _ _ (b.band h.1 ht) (b.band h.1 ht'),
      Body.energy_self, mul_zero, zero_add, b.excess, mul_div_assoc]
    rfl
  · rw [dist_anchor_sq, dist_anchor_zero_sq, lon_anchor]
    ring

variable [DockAPI]

lemma cross_dist (h : c.Hit q) {t t' s : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') (hs : t' ≤ s) :
    dist (c.pair b t) (c.sep b t' s) ^ 2 =
      (t-t')^2 * credit b + (0-s)^2 * rate G B := by
  rw [← c.sep_dist b h ht ht']
  have f := c.turn_film b ht
  have g := c.sep_film b h ht 0
  have k := c.sep_film b h ht' s
  refine tendsto_nhds_unique (c.input.pictureLaw.film_metric f k)
    ((c.input.pictureLaw.film_metric g k).congr' ?_)

  filter_upwards [f, g, k, eventually_gt_atTop 0] with H hf hg hk hH
  have e := c.turn_net b h ht ht' hs hH
  exact congrArg (· / area) (le_antisymm
    (c.net_dist hg.1 hf.1 hk.1 (fun J i w => (e J i w).ge))
    (c.net_dist hf.1 hg.1 hk.1 (fun J i w => (e J i w).le)))

theorem splits : c.Splits where
  linear h b _ ht := by
    apply (sq_eq_sq₀ dist_nonneg (mul_nonneg ht dist_nonneg)).mp
    rw [mul_pow, ← c.sep_zero b h, ← c.sep_zero b h,
      c.cross_dist b h ht le_rfl ht, c.cross_dist b h zero_le_one le_rfl zero_le_one]
    ring
  midpoint h b t ht := by
    rw [← c.sep_zero b h]
    let x := c.pair b (2*t)
    let y := c.sep b 0 (2*t)
    let z := c.sep b t t
    change interp x y (1/2) = z
    apply dist_eq_zero.mp
    apply sq_eq_zero_iff.mp
    apply le_antisymm _ (sq_nonneg _)
    apply (dist_interp_sq_le _ _ _ (by norm_num) (by norm_num)).trans
    have ht2 : 0 ≤ 2*t := by positivity
    unfold x y z
    rw [c.cross_dist b h ht2 ht le_rfl, c.sep_dist b h le_rfl ht,
      c.cross_dist b h ht2 le_rfl ht2]
    exact le_of_eq (by ring)

end Combo

theorem pad [PictureAPI] [SensorAPI] [DockAPI] : PadAPI :=
  ⟨fun c => c.splits⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar
