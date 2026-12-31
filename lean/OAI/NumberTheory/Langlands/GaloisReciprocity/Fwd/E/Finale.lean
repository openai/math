module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Reprise
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Patch
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.BakeAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Kit
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.OctaveFrame
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Cake.Icon
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Cake.Ferry
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Orchestra
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Soft

/-! Final baking of the pitch samples. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E

open Analysis.Langlands

open Physics Pitch _root_.Filter
open scoped _root_.Topology

variable {P : Seed} {I : Type} {U : UFrame I}

open ArithmeticIntersections Delivery
open scoped Ac

variable {f : Farm P U} {y : f.State} {k : f.Sky}

/-- Moderate clipped light is close to nominal. -/
lemma light (hf : f.Healthy) (y : f.State) :
    ∃ d : f.Light, CloseLight y d ∧
      ∃ r, Moderate f.s.M (U.cls r) ∧ ∀ᶠ i in U.f, 0 < r i ∧ (d i).InRange (-r i) (r i) := by
  obtain ⟨r, pos, mod, soft⟩ := (hf.tame_bath y).obtain_pos
  refine ⟨fun i => clip (r i) (y i).bath, ?_, r, mod,
    Eventually.of_forall fun i => ⟨pos i, clip_range (pos i).le _⟩⟩
  have h := f.s.m_huge.negligible_iff.mp soft.close_clip.symm.negligible 1
  rw [pow_one, ← one_div, Frame.M, Frame.hd] at h
  ultra at h
  exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (h.mono fun _ hi => le_trans (le_abs_self _) hi)
    (f.lim_M.const_div_atTop 1)

/-- Cake recipe for the chosen center and light. -/
abbrev recipe (y : f.State) (k : f.Sky) (j : I → ℕ) (d : f.Light) : Recipe U f.geo k where
  A i := (y i).A
  B i := (f i).hall
  y i := (y i).y
  D := d
  J := j

lemma cover (hf : f.Healthy) (p) (hp : p ∈ P.sig.good) :
    openSky U f.geo p :=
  hf.often.mono fun _ hi => hi.good p hp

section

variable {R : Arith} [R.Full] {π : PrimePlaces R} {t : ETape π crumb}
    {j : I → ℕ} {d : f.Light} {b : I → Bins} {c : Cake (recipe y k j d) t}
    {C : Farm.Company y k j}
    (hf : f.Healthy) (hj : f.s.Center j) (hd : CloseLight y d)
    (play : Plays y) (patch : Patched y) (hC : C.Valid) (cake : c.Valid b)

include hf hj hd play patch hC cake in
/-- Billing icons: a cue is read dry and wet; the patched cue for each box
can be used on all visits there. -/
lemma emblem (q : Cue y) (hq : q.Valid) : c.Emblem P.sig.good q.cue where
  dry X := UnitNormal.of_eventually
    (play.sound hq _ (hC.gen_good (X.relax crumb_le)) (fun _ a => a))
  wet X W hp l := UnitNormal.of_eventually
    (play.sound hq _ (hC.wet_good W hp (X.relax crumb_le)) (Farm.addr y k j W _ l))
  patches z δ hδ := by
    obtain ⟨K, pos, works⟩ := patch q hq z δ hδ
    refine ⟨K, pos, ?_⟩
    intro w X fit
    let Y := X.relax crumb_le
    obtain ⟨m, stub, turn⟩ := works _ (hj.mid Y)
    refine ⟨m, ?_, ?_⟩
    · have v := hC.gen_good Y
      have e := turn _ v (fun _ a => a)
      have tuned := cake.dry fit
      exact ⟨UnitNormal.of_eventually e.star',
        e.vel _ (hd.located v tuned) tuned, stub⟩
    · intro W hp
      have v := hC.wet_good W hp Y
      have e := turn _ v (Farm.addr y k j W Y 0)
      have tuned := cake.wet (W := W) fit (cover hf _ hp)
      exact ⟨UnitNormal.of_eventually e.star', e.vel _ (hd.located v tuned) tuned⟩

def booth (c : Cake (recipe y k j d) t) : Booth y t where
  ferry := Cake.ferry t
  icon q := c.icon q.cue

include hf hj hd play patch hC cake in
lemma booth_valid [Gr.VelocityKit] : (booth c).Valid k j d b crumb_le := by
  have icons := emblem hf hj hd play patch hC cake
  exact {
    ferry := Cake.ferry_valid cake.tape P.sig.good
    icon q hq := cake.valid_icon (icons q hq) (cover hf)
    dry m B fit :=
      ⟨c.dry m B, cake.dry fit, fun q hq => ⟨rfl, cake.ready (icons q hq) fit⟩⟩
    wet m B fit W hp :=
      ⟨c.wet m B W, cake.wet fit (cover hf _ hp), c.ready_wet _ _ _,
        fun q _ l => c.icon_wet q.cue m B _ W.lt l⟩ }

end

/-- Extraction in a farm with baking. -/
public theorem finale [Tour] [Patch] [Acting] [Reprise] [Gr.VelocityKit]
    [Coda] [DeliveryAPI] (hu : U.Strong ℝ)
    (hf : f.Healthy) (heated : f.Heated) (hy : f.Tuned y)
    (clear : Farm.Clear y k) (bake : Bake f.s f.geo k) :
    ∃ (B : Base) (_ : B.Valid) (_ : B.R.Coherent) (_ : B.R.Complete), HasSamples B.P P.sig := by
  obtain ⟨j, hj, C, hC⟩ := Tour.get hu hf hy clear
  obtain ⟨d, hd, radius⟩ := light hf y
  have play := Acting.plays hf y
  have patch := Patch.get hf heated y
  have good : (recipe y k j d).Good f.s := ⟨hy.ground, radius, hj⟩
  have := Bins.many_neBot hu
  obtain ⟨b, showtime, served⟩ := ((Reprise.many play hC hd).and (bake.serve good)).exists
  obtain ⟨B, valid, t, c, cake⟩ := served
  have booth := booth_valid hf hj hd play patch hC cake
  have small : crumb ≤ finalBandwidth := by norm_num [crumb, finalBandwidth]
  obtain ⟨_, kit⟩ := Coda.play cake.tape cake.mult P.valid (showtime small booth)
  exact ⟨B, valid, inferInstance, inferInstance,
    DeliveryAPI.deliver cake.tape cake.mult P.valid kit⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E
