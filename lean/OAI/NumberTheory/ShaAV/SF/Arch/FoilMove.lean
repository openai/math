module

public import OAI.NumberTheory.ShaAV.SF.Arch.Foil

/- Modified from ShaFiniteness.Arch.FoilMove; see also credits in ShaFiniteness. -/

/-!
# Comparator leakage under ordinary formal motion

Work probe-block by probe-block with slightly different cuts at
input and output: their score difference pays for the cost of
moving that far on the probe.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Arch

open OAI.NumberTheory.RankCircuits NSA OAI.NumberTheory.HeckeWeil.AR Stage Obj ParamV ProbabilityTheory Photon Jets

variable [FlagTheory.{1}]
    {u : ParamV} {D : ActDataV u} {S : Square D.script}
    {t : Tape S} [t.Valid] {m : Meter (F t.Cut)} (hm : t.Calibrated m)
    {s : ℝ} (c : Canvas t (cellsV u) (widthV u s)) (J : ArchKitV D.arena)

namespace Canvas

omit [t.Valid] [FlagTheory] in
lemma taper_paymentV (hs : 0 < s) {a b x y : ℝ} {p q : ℕ}
    (ha : a = C0 - p * bevelV u) (hb : b = C0 - q * bevelV u)
    (hx : x ≤ a) (hy : b ≤ y + bevelV u) (h : blurV u ≤ x-y) :
    b ≤ a ∧ p ≤ q ∧ fundV u s * (2*(x-y)) ≤ c.span (q-p) := by
  have h₁ : 2 * bevelV u ≤ blurV u := by money only
  have h₂ : b ≤ a := by linarith only [hx,hy,h,h₁,bevel_posV u]
  have hpq : p ≤ q := by
    rw [ha,hb,sub_le_sub_iff_left,mul_le_mul_iff_of_pos_right (bevel_posV u)] at h₂
    exact_mod_cast h₂
  have hpx : 2*(x-y) ≤ (↑(q-p) : ℝ) * (4 * bevelV u) := by
    rw [Nat.cast_sub hpq]
    linarith only [ha,hb,hx,hy,h,h₁]
  refine ⟨h₂,hpq,(mul_le_mul_of_nonneg_left hpx (fund_posV _ hs).le).trans ?_⟩
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by money only [hs]) (by positivity)

variable {M : Type} (l : LayoutV u M)

include hm

private lemma gap_foilV (hs : 0 < s)
    {d : ℕ} [NeZero d] {L : FrameV D d} {g : u.Grid d → Gate} {rel}
    (he : ∀ a b, b ≤ a →
      c.MatchV L g rel (cut (c.photoV m l) a) (cut (c.photoV m l) b) (fluxV u))
    {x y} (h : blurV u ≤ x-y)
    {f : D.script.R} (hf : f.Good D.n) (hp : f.Pure)
    (hc : f.cost D.n ≤ fundV u s * (2*(x-y)))
    (hl : Paint.Sharp L.point rel (wet D.script f) (widthV u s) (fluxV u)) :
    gap ((t.act (L.twist g f)).map (cut (c.foilV m l) x)) (cut (c.foilV m l) y) ≤
      fluxV u + fluxV u + fluxV u := by
  have hxy : y ≤ x := sub_nonneg.mp (le_trans (by money only) h)
  rcases le_or_gt y (-C0) with hy|hy
  · rw [(c.cap_foilV l).cut_top hy,gap_of_le le_top]
    money only
  rcases lt_or_ge C0 x with hx|hx
  · rw [(c.cap_foilV l).cut_bot hx,Hom.map_bot,gap_of_le bot_le]
    money only
  obtain ⟨a,p,ex,-,ha,hx',-⟩ := c.taper_cutV hm l (hy.trans_le hxy) hx
  obtain ⟨b,q,ey,hq,hb,-,hy'⟩ := c.taper_cutV hm l hy (hxy.trans hx)
  obtain ⟨hab,hpq,hc'⟩ := c.taper_paymentV hs ha hb hx' hy' h
  rw [ex,ey]
  exact (he a b hab).gap_taper (rows_leV u) hpq hq hf hp (hc.trans hc') hl

variable (W : WorkshopV D s) (i : Fin u.cap) (β : M → ℤ) (axis : Fin u.dim)
    (hβ : ∀ z, |β z| ≤ u.r)
include hβ

private lemma formal_matchV :
    ∃ rel, Paint.Sharp (W.frameO J i axis).point rel (wet D.script (W.frameO J i axis).raw)
        (widthV u s) (fluxV u) ∧
      ∀ a b, b ≤ a →
        c.MatchV (W.frameO J i axis) (gatesV D.arena l (u.lvl_dvd _) β) rel
          (cut (c.photoV m l) a) (cut (c.photoV m l) b) (fluxV u) := by
  have loc : (W.frameO J i axis).Localized 0 (widthV u s) (fluxV u) (radiusV u) :=
    FrameV.localized_formal J W.pos (W.both (some i)) rfl
      (u.j_sized D.large W.pos (some i)) (u.k_sized D.large W.pos) axis
  obtain ⟨rel,h₁,h₂⟩ := c.image_matchV hm _ (bins_dvdV u)
    (layoutPatternV D.arena l (u.lvl_dvd _) β) (C := u.X)
    (fun w => by show |(β (l.mark w) : ℝ)| ≤ u.r; exact_mod_cast hβ _) (x := 0) loc
  refine ⟨rel,h₁,fun a b hab => ?_⟩
  rw [PatternV.pos_zero] at h₂
  have he : fractureV u u.D u.X (radiusV u) ≤ fluxV u := by money only
  obtain ⟨U,V,hU,hU',hUV,hX,hY⟩ := h₂ a b hab
  exact ⟨U,V,hU,hU',hUV,hX.trans he,hY.trans he⟩

open Op

private lemma gap_cellV (j k : Fin (rowsV u)) (r : ℝ) :
    gap (((t.tiles W.coarseProbe).cell (t.act (W.testO J l i β axis)) j k).map
      (cut (c.foilV m l) (r - halfV u k))) (cut (c.foilV m l) (r - blurV u - halfV u j)) ≤
      fluxV u + fluxV u + fluxV u := by
  have eqn : (t.tiles W.coarseProbe).cell (t.act (W.testO J l i β axis)) j k =
      t.act (block W.coarseProbe j * W.testO J l i β axis * block W.coarseProbe k) := by
    rw [t.act_mul ((rat_block ..).mul (W.testO_good ..).rat) (rat_block ..),
      t.act_mul (rat_block ..) (W.testO_good ..).rat]
    rfl
  rw [eqn]
  rcases lt_or_ge k j with h|h
  · rw [(W.testO_flow ..).zero h,t.act_zero,Hom.zero_map,gap_of_le bot_le]
    money only
  rw [W.testO_eq, ← FrameV.twist_block]
  obtain ⟨rel,hl,he⟩ := c.formal_matchV hm J l W i β axis hβ
  have hv := W.frameO_valid J i axis
  refine c.gap_foilV hm l W.pos he ?_ (((good_block ..).mul hv.good).mul (good_block ..))
    (((pure_block ..).mul hv.pure).mul (pure_block ..))
    ((W.frameO_flow .. |>.cost h).trans ?_) ?_
  · simp only [halfV,fullV,Pi.smul_apply,smul_eq_mul]
    linarith only [tilt_strictAnti.antitone h]

  · rw [depthV,depthV,← mul_sub,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (fund_posV _ W.pos).le
    simp only [halfV,fullV,Pi.smul_apply,smul_eq_mul]
    linarith only [show 0 ≤ blurV u by money only]
  · rw [wet_mul _ ((pure_block ..).mul hv.pure) (pure_block ..),
      wet_mul _ (pure_block ..) hv.pure]
    exact (hl.mask_left _).mask_right _

lemma movement_foilV : movementV t J W l i β axis (c.foilV m l) (halfV u) ≤ tolV u := by
  let z := (blocksV t W).add (c.foilV m l) (halfV u)
  let f := t.act (W.testO J l i β axis)
  have cap : InCap (-r0) r0 z := by
    apply Blocks.mix_cap
    have hr : 2*C0 ≤ r0 := by money only
    intro j
    refine ((c.cap_foilV l).shift _).mono ?_ ?_ <;>
      simp only [halfV,fullV,Pi.smul_apply,smul_eq_mul] <;>
      linarith only [hr,tilt_large j,tilt_nonpos j]
  have hg (r) : gap (cut (warp f z) r) (cut z (r-blurV u)) ≤
      rowsV u * ((rowsV u : ℝ) * (fluxV u + fluxV u + fluxV u)) := by
    dsimp only [f,z]
    rw [cut_warp (W.testO_auto t J l i β axis).bij,Blocks.cut_add,Blocks.cut_add]
    rw [show blocksV t W = (t.tiles W.coarseProbe).blocks from rfl]
    refine ((t.tiles W.coarseProbe).gap_glue ..).trans
      ((Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
        c.gap_cellV hm J l W i β axis hβ j k r).trans ?_)
    simp [mul_add]
  refine (dist_of_leakage (neg_le_self (by money only)) (cap.warp f) cap t.rate_cut
    (len_warp _ _) (by money only) hg).trans ?_
  rw [sub_neg_eq_add]
  money only

omit hβ in
lemma comparator_foilV {Y} (hy : dist (c.photoV m l) Y ≤ 4 * seedErrV u) :
    ComparatorV t J W l Y (c.foilV m l) where
  symm := c.symmetric_foilV hm l
  motion := c.movement_foilV hm J l W
  close := (dist_triangle ..).trans ((add_le_add (c.dist_foilV hm l)
    ((dist_clip_le ..).trans hy)).trans (by money only))

end Canvas
end OAI.NumberTheory.ShaFiniteness.Arch
