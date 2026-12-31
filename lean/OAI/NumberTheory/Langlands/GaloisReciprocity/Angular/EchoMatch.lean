module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Mist
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Shelter
import OAI.NumberTheory.Langlands.GaloisReciprocity.ShotOps
import OAI.Analysis.Langlands.Growth.Tropical

/-!
# Lens compatibility of activated scores

Response matching on any interval is used to get fine prices even
for error tolerances that are not fine.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
open Real Tiles Tiles.Stage

variable {K : Sky} {S : Static} {c : Tempo} {F : Surface K S} {C : Climate S}
  {f : Frame c K} {s : Side} {b : Band}


variable {A : Alphabet} {X Y : Shape K}

section
variable (F)

/-- Look from left slot. -/
def lookL (d : Shot) (X Y : Shape K) :=
  (F.left d X Y).comp (F.reduce X)

/-- Look from right slot. -/
def lookR (d : Shot) (X Y : Shape K) :=
  (F.right d X Y).comp (F.reduce Y)

/-- Area times distance of symmetric clippings after both specializations. -/
def fog (d : Shot) (X Y : Shape K) (R : ℝ) (a : F.board.Flag A) : ℝ :=
  d.area X Y * mist (((lookL F d X Y).flag a).clip (-R) R)
    (((lookR F d X Y).flag a).clip (-R) R)
end

namespace Setup
variable (h : Setup F C f)
include h

lemma lens : F.LensLaw := h.ready.sound.toLensLaw

lemma faithfulL {d : Shot} (hd : d.On X Y) :
    (lookL F d X Y).Fidelity := h.slot.lensReduction h.lens hd

lemma faithfulR {d : Shot} (hd : d.On X Y) :
    (lookR F d X Y).Fidelity := by
  have m := h.slot.lensReduction h.lens hd.flip
  unfold Surface.left at m
  rw [h.lens.lens_flip] at m
  exact m

lemma fog_mismatch (x : f.Fire s S A) (R : ℝ) (d : Shot) (X Y : Shape K) :
    fog F d X Y R (h.flare x) ≤
      2*c.depth * F.mismatch d X Y (h.spark x)
        ((-R - -c.depth) / (2*c.depth)) ((R - -c.depth) / (2*c.depth)) := by
  unfold fog lookL lookR
  simp only [Beam.flag_comp, h.flare_slot]
  have hp : 0 < 2*c.depth := by tropical [c.depth_pos]
  simp only [Beam.flag_addConst, Beam.flag_scale, clip_affine _ hp, Surface.mismatch]
  rw [mul_left_comm (2*c.depth) (d.area ..)]
  exact mul_le_mul_of_nonneg_left
    ((mist_addConst ..).trans (mist_scale _ _ hp.le)) (d.area_nonneg ..)

end Setup

namespace Venue
variable (v : Venue F C f b) {R : ℝ}
include v

lemma clearing (x : f.Fire s S A) (hr : 1 ≤ R) (hdp : R ≤ c.depth)
    (t : Side) (ry : Y.Regular) (ha : (f.bank s).Apart Y)
    {ι : Type} [Fintype ι] (d : ι → Shot) (hd : Shot.Star d (f.X t b) (fun _ ↦ Y)) :
    ∑ i, fog F (d i) (f.X t b) Y R (v.flare x) ≤
      40 * R * (b.vol t * c.rate b 0) := by
  let l := (-R - -c.depth) / (2*c.depth)
  let u := (R - -c.depth) / (2*c.depth)
  have hp : 0 < 2*c.depth := by tropical [c.depth_pos]
  have hw : u - l = R / c.depth := by
    dsimp [u,l]
    rw [← sub_div]
    ring
  have hl : 0 ≤ l := div_nonneg (by linarith) hp.le
  have hu : u ≤ 1 := (div_le_one hp).mpr (by linarith)
  have hlu : l ≤ u := div_le_div_of_nonneg_right (by linarith) hp.le
  have a := v.ready.sound.matching (v.bank s) _ _ (v.fuel_ok x) d (f.X t b) _ hd
    (v.reg v.band _) (v.apart v.fits _ _) (fun _ ↦ ry) (fun _ ↦ ha) l u hl hu hlu
  apply (Finset.sum_le_sum fun i _ ↦ v.fog_mismatch x R (d i) _ _).trans
  rw [← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left a hp.le).trans
  rw [hw]
  have e : c.z (-1000000) ≤ R / c.depth := by
    tropical unfold [Tempo.depth, Tempo.z] [hr, v.big.stock]
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (v.allowance s t e) zero_le_two) hp.le).trans
  apply le_of_eq
  field_simp [c.depth_pos.ne']
  ring

private lemma single_sq (x : f.Fire s S A) (hr : 1 ≤ R) (hdp : R ≤ c.depth)
    (t : Side) (ry : Y.Regular) (ha : (f.bank s).Apart Y) (d : Shot) (hd : d.On (f.X t b) Y) :
    d.area (f.X t b) Y *
      dist (((lookL F d _ _).flag (v.flare x)).clip (-R) R)
        (((lookR F d (f.X t b) Y).flag (v.flare x)).clip (-R) R) ^ 2 ≤
      2*R * (40 * R * (b.vol t * c.rate b 0)) := by
  have a := v.clearing x hr hdp t ry ha (fun _ : Unit ↦ d)
    ⟨fun _ ↦ hd, fun _ _ _ => Subsingleton.elim ..⟩
  rw [Fintype.sum_unique] at a
  have hp : 0 ≤ R := zero_le_one.trans hr
  apply (mul_le_mul_of_nonneg_left (dist_sq_mist hp ?_ ?_) (d.area_nonneg ..)).trans
  · rw [mul_left_comm (d.area ..) (2*R)]
    exact mul_le_mul_of_nonneg_left a (by positivity)
  all_goals exact Score.inRange_clip _ (neg_le_self hp)

lemma match_echo {x : f.Fire s S A} (hx : ∀ i, Tail (x i) (c.M^100))
    (hr : Radius c R)
    (t : Side) {b' : Band} (hb' : FitsBand c.T b')
    (d : Shot) (hd : d.Valid K) :
    let X := f.X t b
    let Y := f.X t.flip b'
    d.area X Y * dist
      ((lookL F d X Y).flag (v.echo x))
      ((lookR F d X Y).flag (v.echo x)) ^ 2 ≤
      d.area X Y * (c.k / R : ℝ)^2 + b.cost t c.k R := by
  intro X Y
  have hon : d.On X Y :=
    ⟨hd, f.ribbon.short v.band _, f.ribbon.short hb'.toGood _⟩
  have hdp : R ≤ c.depth := by tropical unfold [Tempo.depth, Tempo.z] [hr.upper, v.big.stock]
  let view := fun w : Beam F.board (F.lens d X Y).screen =>
    (w.flag (v.flare x)).clip (-R) R
  have e : ∀ w : Beam F.board (F.lens d X Y).screen, w.Fidelity →
      dist (view w) (w.flag (v.echo x)) ≤ c.M^300/R := by
    intro w hw
    apply (dist_triangle _ (w.flag (v.flare x)) _).trans
    apply (add_le_add ((Tail.flag hw (v.tail_flare hx)).tail R hr.pos)
      ((hw.dist_le ..).trans (v.dist_flare hx))).trans
    tropical [hr.pos, hdp, v.big.stock]
  let l := lookL F d X Y
  let r := lookR F d X Y
  have tr := dist_triangle4 (l.flag (v.echo x)) (view l) (view r) (r.flag (v.echo x))
  rw [dist_comm _ (view l)] at tr
  have sq := v.single_sq x hr.lower hdp t (v.reg hb'.toGood _) (v.apart hb' _ _) d hon
  have hp : 0 ≤ dist (l.flag (v.echo x)) (r.flag (v.echo x)) := dist_nonneg
  tropical [tr, hp, sq, e l (v.faithfulL hon), e r (v.faithfulR hon), d.area_nonneg X Y,
    hr.pos, v.cash t hr, c.cast_k, v.big.cost_k v.band t hr.pos.le]

end Venue

lemma clip_fixed {X : Rack} {a b : ℝ} {x : X.Flag A} (h : x.InRange a b) :
    x.clip a b = x :=
  Score2.ext (congrArg Score.ge h.clip_eq)

lemma Venue.match_tower (v : Venue F C f b) (x : f.Fire s S A)
    {ι : Type} [Fintype ι] (d : ι → Shot)
    (hd : Shot.Star d (f.X s b) (fun _ ↦ f.tower s)) :
    let X := f.X s b
    let Y := f.tower s
    ∑ i, (d i).area X Y *
      mist ((lookL F (d i) X Y).flag (v.flare x)) ((lookR F (d i) X Y).flag (v.flare x)) ≤
      c.z 20000 := by
  have hr : 1 ≤ c.depth := by tropical unfold [Tempo.depth, Tempo.z] [v.big.stock]
  have h := v.clearing x hr le_rfl s (v.tower s).reg (v.disjoint s) d hd
  simp only [fog, clip_fixed (Beam.flag_inRange _ (v.range_flare x))] at h
  refine h.trans ?_
  tropical unfold [Tempo.depth, Tempo.z] [v.big.stock, v.big.vol_bnd v.fits s,
    v.big.rate_q v.fits le_rfl (exp_pos _).le]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
