module

public import OAI.NumberTheory.ShaAV.SF.Arch.Image
public import OAI.NumberTheory.ShaFiniteness.Arch.Gaussian

/- Modified from ShaFiniteness.Arch.ImageMatch; see also credits in ShaFiniteness. -/

/-!
# Matching the images

For each mesh component replace the bent image by a reading at
the localization label. The error estimate does not scale with
the number of mesh components.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Arch

open OAI.NumberTheory.RankCircuits NSA OAI.NumberTheory.HeckeWeil.AR Stage Obj ParamV ProbabilityTheory Photon

variable [FlagTheory.{1}]
    {u : ParamV} {D : ActDataV u} {S : Square D.script}
    {t : Tape S} [t.Valid] {m : Meter (F t.Cut)} (hm : t.Calibrated m)
    {n : ℕ} {w : ℝ} (c : Canvas t n w)
    {d k : ℕ} [NeZero d] [NeZero k]
    (L : FrameV D d) {hd : d ∣ u.D} {hk : k ∣ u.D} (hb : u.R ∣ k)
    (p : PatternV u.dim hd hk)

@[money_unfold] def fractureV (u : ParamV) (k : ℕ) (C R : ℝ) :=
  √(8 * grainV u (18 * (u.dim:ℝ) * u.R * (C*R + 3/k)))

namespace Canvas

abbrev WindowV (D : ActDataV u) (d : ℕ) := D.View × u.Grid d

def pixelsAtV (m : Meter (F t.Cut)) (p : PatternV u.dim hd hk) (f : WindowV D d → u.Grid u.D)
    (z : WindowV D d) := pixelV m (p.pos (f z)) z.1

def shiftAtV (hd : d ∣ u.D) (x : u.Grid u.D) (z : WindowV D d) :=
  GridV.inc hd z.2 + x

def labelAtV (s : D.View → u.Grid d → u.Grid u.D) (z : WindowV D d) :=
  (projectV (D.lens z.1)).symm (s z.1 z.2)

include hb
omit [FlagTheory] [NeZero d] [NeZero k] in
lemma orbit_posV (x) : OrbitV (bins_dvdV u) (p.pos x) := (p.orbit x).mono hb
include hm

omit [NeZero d] [NeZero k] in
private lemma move_pixelV (x : u.Grid u.D) (r) (z : WindowV D d) :
    t.motion (p.gate z.2) (cut (pixelV m (p.pos x) z.1) r) =
      cut (pixelsAtV m p (shiftAtV hd x) z) r := by
  rw [t.motion_apply, ← hm.cut_act, pixelsAtV, pixelV, pixelV,
    m.act_f_eq u.base ((orbit_posV hb p x).bin_balanced _)]
  exact congrArg (fun f => cut (m.f u.base f) r) (funext fun w => p.bin_gate _ _ _ w)

omit [NeZero k] in
lemma bend_imageV (x : u.Grid u.D) (r) :
    (t.act (L.bend p.gate)).map (cut (c.imageV m (p.pos x)) r) =
      cut ((c.mesh L.point).blocks.mix (pixelsAtV m p (shiftAtV hd x))) r := by
  have hx := orbit_posV hb p x
  rw [imageV, Blocks.cut_mix,
    c.bend_glueV _ _ (fun v => cheap_pixelV hm hx v r) (fun v => inv_pixelV hm hx v r),
    Blocks.cut_mix]
  exact congrArg _ (funext (move_pixelV hm hb p x r))

variable {C R : ℝ} (hC : ∀ w, |(p.b w : ℝ)| ≤ C)

include hC

lemma near_labelV {x : u.Grid u.D} {s} (h : FrameV.Nearby D s x R) (r) :
    dist ((t.act (L.bend p.gate)).map (cut (c.imageV m (p.pos x)) r))
      ((c.mesh L.point).blocks.glue (fun z => cut (pixelsAtV m p (labelAtV s) z) r)) ≤
      fractureV u k C R := by
  have bal (f : WindowV D d → u.Grid u.D) (z : WindowV D d) :=
    (orbit_posV hb p (f z)).bin_balanced (D.lens z.1)
  have spl := c.mesh_splitsV hm L.point
  rw [c.bend_imageV hm L hb p, ← Blocks.cut_mix]
  refine gaussian_cut_le (v := 2) (by norm_num) (law_mixV spl (bal _)) (law_mixV spl (bal _))
    t.rate_cut (Real.sqrt_nonneg _) ?_ r
  refine le_trans ?_ ((Real.sqrt_le_iff.mp le_rfl).2)
  refine mul_le_mul_of_nonneg_left
    (dist_mixV hm spl (bal _) (bal _) (fun z => ?_)) (by norm_num)
  refine p.prob_ne_bin hb _ hC ?_
  rw [labelAtV, ← project_valV _ ((projectV _).symm _), AddEquiv.apply_symm_apply,
    shiftAtV, AddSubgroup.coe_add, GridV.coe_inc]
  exact h z.1 z.2

lemma image_matchV {x : u.Grid u.D} {ε : ℝ} (h : L.Localized x w ε R) :
    ∃ rel, Paint.Sharp L.point rel (wet D.script L.raw) w ε ∧
      ∀ a b : ℝ, b ≤ a →
      c.MatchV L p.gate rel (cut (c.imageV m p.start) a) (cut (c.imageV m (p.pos x)) b)
        (fractureV u k C R) := by
  obtain ⟨s,t',hs,ht,hl⟩ := h
  refine ⟨_,hl,fun a b hab => ?_⟩
  rw [← p.pos_zero]
  refine ⟨_,_,?_,?_,?_, c.near_labelV hm L hb p hC (x := 0) hs a,
    c.near_labelV hm L hb p hC ht b⟩
  · exact fun _ => cheap_pixelV hm (orbit_posV hb p _) _ _
  · exact fun _ => inv_pixelV hm (orbit_posV hb p _) _ _
  · intro v i j hij
    simp only [pixelsAtV,labelAtV,hij]
    exact antitone_cut _ hab

end Canvas
end OAI.NumberTheory.ShaFiniteness.Arch
