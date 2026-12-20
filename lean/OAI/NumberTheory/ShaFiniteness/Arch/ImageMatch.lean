module

public import OAI.NumberTheory.ShaFiniteness.Arch.Image
public import OAI.NumberTheory.ShaFiniteness.Arch.Gaussian

/-!
# Matching the images

For each mesh component replace the bent image by a reading at
the localization label. The error estimate does not scale with
the number of mesh components.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Arch

open OAI.NumberTheory.RankCircuits EC NSA OAI.NumberTheory.HeckeWeil.AR Stage Obj Param ProbabilityTheory Photon

variable [FlagTheory.{1}]
    {u : Param} {E : Geo} {D : ActData E u} {S : Square D.script}
    {t : Tape S} [t.Valid] {m : Meter (F t.Cut)} (hm : t.Calibrated m)
    {n : ℕ} {w : ℝ} (c : Canvas t n w)
    {d k : ℕ} [NeZero d] [NeZero k]
    (L : Frame D d) {hd : d ∣ u.D} {hk : k ∣ u.D} (hb : u.r ∣ k)
    (p : Pattern hd hk)

@[money_unfold] def fracture (u : Param) (k : ℕ) (C R : ℝ) :=
  √(8 * grain u (18 * u.r * (C*R + 3/k)))

namespace Canvas

abbrev Window (D : ActData E u) (d : ℕ) := D.View × Grid d

def pixelsAt (m : Meter (F t.Cut)) (p : Pattern hd hk) (f : Window D d → Grid u.D)
    (z : Window D d) := pixel m (p.pos (f z)) z.1

def shiftAt (hd : d ∣ u.D) (x : Grid u.D) (z : Window D d) :=
  Grid.inc hd z.2 + x

def labelAt (s : D.View → Grid d → Grid u.D) (z : Window D d) :=
  (project (D.lens z.1)).symm (s z.1 z.2)


include hb
omit [FlagTheory] [NeZero d] [NeZero k] in
lemma orbit_pos (x) : Orbit (bins_dvd u) (p.pos x) := (p.orbit x).mono hb
include hm

omit [NeZero d] [NeZero k] in
private lemma move_pixel (x : Grid u.D) (r) (z : Window D d) :
    t.motion (p.gate z.2) (cut (pixel m (p.pos x) z.1) r) =
      cut (pixelsAt m p (shiftAt hd x) z) r := by
  rw [t.motion_apply, ← hm.cut_act, pixelsAt, pixel, pixel,
    m.act_f_eq u ((orbit_pos hb p x).bin_balanced _)]
  exact congrArg (fun f => cut (m.f u f) r) (funext fun w => p.bin_gate _ _ _ w)

omit [NeZero k] in
lemma bend_image (x : Grid u.D) (r) :
    (t.act (L.bend p.gate)).map (cut (c.image m (p.pos x)) r) =
      cut ((c.mesh L.point).blocks.mix (pixelsAt m p (shiftAt hd x))) r := by
  have hx := orbit_pos hb p x
  rw [image, Blocks.cut_mix,
    c.bend_glue _ _ (fun v => cheap_pixel hm hx v r) (fun v => inv_pixel hm hx v r),
    Blocks.cut_mix]
  exact congrArg _ (funext (move_pixel hm hb p x r))

variable {C R : ℝ} (hC : ∀ w, |(p.b w : ℝ)| ≤ C)

include hC

lemma near_label {x : Grid u.D} {s} (h : Frame.Nearby D s x R) (r) :
    dist ((t.act (L.bend p.gate)).map (cut (c.image m (p.pos x)) r))
      ((c.mesh L.point).blocks.glue (fun z => cut (pixelsAt m p (labelAt s) z) r)) ≤
      fracture u k C R := by
  have bal (f : Window D d → Grid u.D) (z : Window D d) :=
    (orbit_pos hb p (f z)).bin_balanced (D.lens z.1)
  have spl := c.mesh_splits hm L.point
  rw [c.bend_image hm L hb p, ← Blocks.cut_mix]
  refine gaussian_cut_le (v := 2) (by norm_num) (law_mix spl (bal _)) (law_mix spl (bal _))
    t.rate_cut (Real.sqrt_nonneg _) ?_ r
  refine le_trans ?_ ((Real.sqrt_le_iff.mp le_rfl).2)
  refine mul_le_mul_of_nonneg_left
    (dist_mix hm spl (bal _) (bal _) (fun z => ?_)) (by norm_num)
  refine p.prob_ne_bin hb _ hC ?_
  rw [labelAt, ← project_val _ ((project _).symm _), AddEquiv.apply_symm_apply,
    shiftAt, AddSubgroup.coe_add, Grid.coe_inc]
  exact h z.1 z.2

lemma image_match {x : Grid u.D} {ε : ℝ} (h : L.Localized x w ε R) :
    ∃ rel, Paint.Sharp L.point rel (wet D.script L.raw) w ε ∧
      ∀ a b : ℝ, b ≤ a →
      c.Match L p.gate rel (cut (c.image m p.start) a) (cut (c.image m (p.pos x)) b)
        (fracture u k C R) := by
  obtain ⟨s,t',hs,ht,hl⟩ := h
  refine ⟨_,hl,fun a b hab => ?_⟩
  rw [← p.pos_zero]
  refine ⟨_,_,?_,?_,?_, c.near_label hm L hb p hC (x := 0) hs a,
    c.near_label hm L hb p hC ht b⟩
  · exact fun _ => cheap_pixel hm (orbit_pos hb p _) _ _
  · exact fun _ => inv_pixel hm (orbit_pos hb p _) _ _
  · intro v i j hij
    simp only [pixelsAt,labelAt,hij]
    exact antitone_cut _ hab

end Canvas
end OAI.NumberTheory.ShaFiniteness.Arch
