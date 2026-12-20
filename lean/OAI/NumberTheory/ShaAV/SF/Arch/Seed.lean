module

public import OAI.NumberTheory.ShaAV.SF.Arch.Enlarge
public import OAI.NumberTheory.ShaAV.SF.Arch.Foil
import OAI.NumberTheory.ShaAV.SF.Arch.Clip

/- Modified from ShaFiniteness.Arch.Seed; see also credits in ShaFiniteness. -/

/-!
# Checking the seed and height
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Arch

open OAI.NumberTheory.RankCircuits NSA OAI.NumberTheory.HeckeWeil.AR Stage Obj ParamV ProbabilityTheory Photon Jets

variable [FlagTheory.{1}]
    {u : ParamV} {D : ActDataV u} {S : Square D.script}
    {t : Tape S} [t.Valid] {m : Meter (F t.Cut)} (hm : t.Calibrated m)
    {s : ℝ} (c : Canvas t (cellsV u) (widthV u s)) (J : ArchKitV D.arena)
    (W : WorkshopV D s)
    {M : Type} (l : LayoutV u M)

namespace Canvas

open Pas

include hm

variable {Y : F t.Cut} (hy : dist (c.photoV m l) Y ≤ 4 * seedErrV u)

include hy

lemma correlationV : 1 ≤ pair (clip Y (-C0) C0) (m.f u.base l.y) := by
  let X := c.photoV m l
  let Z := clip X (-C0) C0
  let Yc := clip Y (-C0) C0
  let F := m.f u.base l.y
  have hx := orbit_centerV (D := D) l
  have hb := c.prism_splitsV hm
  -- Pairing loss due to clipping depends only on variance 2, not
  -- on the (larger) variance of the full reading F.
  have mono : pair Z X ≤ pair Z F := by
    rw [pair_comm Z, pair_comm Z]
    unfold F
    rw [← (hb.fits_f u.base l.y).mix_const]
    refine hb.clip_mix_f t.rate_cut u.base (-C0) C0
      (fun _ => l.y.balanced) (fun v => hx.bin_balanced (D.lens v)) ?_
    intro v x y h
    simp only [binV, centerV, h]
  have law : displ 0 X = gaussianReal 0 2 := c.law_imageV hm hx
  have sz : size X ^ 2 = 2 := c.size_imageV hm hx
  have loss : 2 - pair Z X ≤ 1/2 := by
    nth_rw 1 [← sz, ← pair_self]
    refine (abs_le.mp (abs_pair_sub_left X Z X)).2.trans ?_
    refine (mul_le_mul (tail (show 0 < C0 by money only) law)
      (le_of_sq_le_sq (sz.trans_le (show (2:ℝ) ≤ 2 ^ 2 by norm_num)) (by norm_num))
      (size_nonneg _) (by positivity)).trans (by money only)
  -- The small construction error absorbs even the full variance.
  have sizeF : size F ≤ u.Y := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [m.size_f_sq u.base l.y.balanced, t.rate_cut, ← ParamV.g]
    money only
  have err : pair Z F - pair Yc F ≤ 1/2 := by
    refine (abs_le.mp (abs_pair_sub_left Z Yc F)).2.trans ?_
    refine (mul_le_mul ((dist_clip_le ..).trans hy) sizeF
      (size_nonneg _) (by money only)).trans (by money only)
  change 1 ≤ pair Yc F
  linarith only [mono, loss, err]

variable {B : NSA.Obj.{0}} [HIdx B] (q : HP D.S B)
    (ho : hpOrth W.port q) (hs : SourceV m l q Y s)
include ho hs

lemma seedV : SeedV t m J W l Y where
  source := by
    obtain ⟨z,f,hz,hf,-,-,e⟩ := hs
    exact ⟨z,f,hz,hf,e⟩
  recipe_Y := hs.recipe
  fresh_Y := hs.fresh hm ho
  size_Y := by
    have hx : size (c.photoV m l) ≤ 3/2 :=
      le_of_sq_le_sq ((c.size_imageV hm (orbit_centerV l)).trans_le (by norm_num)) (by positivity)
    exact (size_triangle ..).trans ((add_le_add ((dist_comm ..).trans_le hy) hx).trans
      (by linarith only [show 4 * seedErrV u ≤ 1/2 by money only]))
  correlation := c.correlationV hm l hy
  absorb q hq a := c.absorbV hm l q hq a hy
  testF β hβ x := by
    refine (dist_triangle4 ..).trans ((add_le_add (add_le_add
      ((dist_warp ..).trans_le ((dist_comm ..).trans_le hy))
      (c.testF_photoV hm J W l β hβ x))
      ((dist_gateAct ..).trans_le hy)).trans (by money only))

omit hy

lemma start_roundV (hB : SmallPort B D.n) : StartV t m W Y ((ribbonV u).round Y) := by
  have h := (ribbonV u).supports_round Y
  refine ⟨⟨h.simple, by simpa only [ribbon_loV,ribbon_hiV] using h.cap,
    ⟨l.y.bits,h.cases_cut .top .bot (fun i => ?_)⟩, ?_⟩, ?_, ?_⟩
  · rw [Levels.cut_round]
    exact hs.recipe _
  · refine ⟨_, hpPair W.port q ho,
      ((pool_smallV _ _ _ D.large W.pos).prod (u.k_sized D.large W.pos).small).prod hB,
      fun p hp => ⟨?_, h.cases_cut .top .bot (fun i => ?_)⟩⟩
    · simpa using hp.sub_right hpFst
    · rw [Levels.cut_round]
      exact hs.fresh hm (by simpa using hp.sub_right hpSnd) _
  · have d := (ribbonV u).dist_round_clip Y
    rw [t.rate_cut,Real.sqrt_one,one_mul,ribbon_loV,ribbon_hiV] at d
    exact d.trans ((ribbon_meshV u).trans (by money only))
  · rw [h.spread_eq t.ht_bot,t.ht_top,mul_zero,zero_add]
    simp_rw [Levels.cut_round]
    refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hs.ht hm W.pos.le _)
      ((ribbonV u).jump_pos i).le).trans ?_
    rw [← Finset.sum_mul,Levels.sum_jump,ribbon_loV,ribbon_hiV,sub_neg_eq_add]
    money only [W.pos]

end Canvas
end OAI.NumberTheory.ShaFiniteness.Arch
