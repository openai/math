module

public import OAI.NumberTheory.ShaFiniteness.Arch.Enlarge
public import OAI.NumberTheory.ShaFiniteness.Arch.Foil
public import OAI.NumberTheory.ShaFiniteness.Flags.LevelsLaw

/-!
# Checking the seed and height
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Arch

open OAI.NumberTheory.RankCircuits EC NSA OAI.NumberTheory.HeckeWeil.AR Stage Obj Param ProbabilityTheory Photon Jets

variable [FlagTheory.{1}]
    {u : Param} {E : Geo} {D : ActData E u} {S : Square D.script}
    {t : Tape S} [t.Valid] {m : Meter (F t.Cut)} (hm : t.Calibrated m)
    {s : ℝ} (c : Canvas t (cells u) (width u s)) (J : ArchKit D.arena)
    (W : Workshop D s)
    {M : Type} (l : Layout u M)

namespace Canvas

open Pas

include hm

lemma pair_photo : pair (c.photo m l) (m.f u l.y) = 2 := by
  have hx := orbit_center (D := D) l
  have hb := c.prism_splits hm
  have hd : dist (m.f u l.y) (c.photo m l) ^ 2 =
      Real.log (Nat.card u.Γ) / u.h - 2 := by
    rw [← (hb.fits_f u l.y).mix_const, photo, image]
    unfold pixel
    rw [hb.dist_mix_f_sq u (fun _ => l.y.balanced) (fun _ => hx.bin_balanced _),
      t.rate_cut, one_mul, sub_div,grid_log_div]
    intro v x y h
    simp only [bin, center,h]
  have hs : size (c.photo m l) ^ 2 = 2 := c.size_image hm hx
  rw [dist_sq_eq, m.size_f_sq u l.y.balanced,t.rate_cut,hs] at hd
  rw [pair_comm]; linarith only [hd]


variable {Y : F t.Cut} (hy : dist (c.photo m l) Y ≤ 4 * seedErr u)

include hy

lemma correlation : 1 ≤ pair (clip Y (-C0) C0) (m.f u l.y) := by
  let Z := clip Y (-C0) C0
  have hx : displ 0 (c.photo m l) = gaussianReal 0 2 :=
    c.law_image hm (orbit_center l)
  have hd : dist (c.photo m l) Z ≤ 1 / 10^10 :=
    (dist_triangle ..).trans ((add_le_add (tail (show 0 < C0 by money only) hx)
      ((dist_clip_le ..).trans hy)).trans (by money only))
  have hs : size (m.f u l.y) ≤ 10^6 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [m.size_f_sq u l.y.balanced, t.rate_cut, ← Param.g]
    money only
  have h := (abs_le.mp (abs_pair_sub_left (c.photo m l) Z (m.f u l.y))).2.trans
    (mul_le_mul hd hs (size_nonneg _) (by positivity))
  rw [c.pair_photo hm] at h
  linarith only [h]


variable {B : NSA.Obj.{0}} [HIdx B] (q : HP D.S B)
    (ho : hpOrth W.port q) (hs : Source m l q Y s)
include ho hs

lemma seed : Seed t m J W l Y where
  source := by
    obtain ⟨z,f,hz,hf,-,-,e⟩ := hs
    exact ⟨z,f,hz,hf,e⟩
  recipe_Y := hs.recipe
  fresh_Y := hs.fresh hm ho
  size_Y := by
    have hx : size (c.photo m l) ≤ 3/2 :=
      le_of_sq_le_sq ((c.size_image hm (orbit_center l)).trans_le (by norm_num)) (by positivity)
    exact (size_triangle ..).trans ((add_le_add ((dist_comm ..).trans_le hy) hx).trans
      (by linarith only [show 4 * seedErr u ≤ 1/2 by money only]))
  correlation := c.correlation hm l hy
  absorb q hq a := c.absorb hm l q hq a hy
  testF β hβ x := by
    refine (dist_triangle4 ..).trans ((add_le_add (add_le_add
      ((dist_warp ..).trans_le ((dist_comm ..).trans_le hy))
      (c.testF_photo hm J W l β hβ x))
      ((dist_gateAct ..).trans_le hy)).trans (by money only))

omit hy

lemma start_round (hB : SmallPort B D.n) : Start t m W Y ((ribbon u).round Y) := by
  have h := (ribbon u).supports_round Y
  refine ⟨⟨h.simple, by simpa only [ribbon_lo,ribbon_hi] using h.cap,
    ⟨l.y.bits,h.cases_cut .top .bot (fun i => ?_)⟩, ?_⟩, ?_, ?_⟩
  · rw [Levels.cut_round]
    exact hs.recipe _
  · refine ⟨_, hpPair W.port q ho,
      ((pool_small _ _ _ D.large W.pos).prod (u.k_sized D.large W.pos).small).prod hB,
      fun p hp => ⟨?_, h.cases_cut .top .bot (fun i => ?_)⟩⟩
    · simpa using hp.sub_right hpFst
    · rw [Levels.cut_round]
      exact hs.fresh hm (by simpa using hp.sub_right hpSnd) _
  · have d := (ribbon u).dist_round_clip Y
    rw [t.rate_cut,Real.sqrt_one,one_mul,ribbon_lo,ribbon_hi] at d
    exact d.trans ((ribbon_mesh u).trans (by money only))
  · rw [h.spread_eq t.ht_bot,t.ht_top,mul_zero,zero_add]
    simp_rw [Levels.cut_round]
    refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hs.ht hm W.pos.le _)
      ((ribbon u).jump_pos i).le).trans ?_
    rw [← Finset.sum_mul,Levels.sum_jump,ribbon_lo,ribbon_hi,sub_neg_eq_add]
    money only [W.pos]

end Canvas
end OAI.NumberTheory.ShaFiniteness.Arch
