module

public import OAI.NumberTheory.ShaFiniteness.Arch.Foil

/-!
# Comparator leakage under ordinary formal motion

Work probe-block by probe-block with slightly different cuts at
input and output: their score difference pays for the cost of
moving that far on the probe.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Arch

open OAI.NumberTheory.RankCircuits EC NSA OAI.NumberTheory.HeckeWeil.AR Stage Obj Param ProbabilityTheory Photon Jets

variable [FlagTheory.{1}]
    {u : Param} {E : Geo} {D : ActData E u} {S : Square D.script}
    {t : Tape S} [t.Valid] {m : Meter (F t.Cut)} (hm : t.Calibrated m)
    {s : ℝ} (c : Canvas t (cells u) (width u s)) (J : ArchKit D.arena)

namespace Canvas

omit [t.Valid] [FlagTheory] in
lemma taper_payment (hs : 0 < s) {a b x y : ℝ} {p q : ℕ}
    (ha : a = C0 - p * bevel u) (hb : b = C0 - q * bevel u)
    (hx : x ≤ a) (hy : b ≤ y + bevel u) (h : blur u ≤ x-y) :
    b ≤ a ∧ p ≤ q ∧ fund u s * (2*(x-y)) ≤ c.span (q-p) := by
  have h₁ : 2 * bevel u ≤ blur u := by money only
  have h₂ : b ≤ a := by linarith only [hx,hy,h,h₁,bevel_pos u]
  have hpq : p ≤ q := by
    rw [ha,hb,sub_le_sub_iff_left,mul_le_mul_iff_of_pos_right (bevel_pos u)] at h₂
    exact_mod_cast h₂
  have hpx : 2*(x-y) ≤ (↑(q-p) : ℝ) * (4 * bevel u) := by
    rw [Nat.cast_sub hpq]
    linarith only [ha,hb,hx,hy,h,h₁]
  refine ⟨h₂,hpq,(mul_le_mul_of_nonneg_left hpx (fund_pos _ hs).le).trans ?_⟩
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by money only [hs]) (by positivity)


variable {M : Type} (l : Layout u M)

include hm

private lemma gap_foil (hs : 0 < s)
    {d : ℕ} [NeZero d] {L : Frame D d} {g : Grid d → Gate} {rel}
    (he : ∀ a b, b ≤ a →
      c.Match L g rel (cut (c.photo m l) a) (cut (c.photo m l) b) (flux u))
    {x y} (h : blur u ≤ x-y)
    {f : D.script.R} (hf : f.Good D.n) (hp : f.Pure)
    (hc : f.cost D.n ≤ fund u s * (2*(x-y)))
    (hl : Paint.Sharp L.point rel (wet D.script f) (width u s) (flux u)) :
    gap ((t.act (L.twist g f)).map (cut (c.foil m l) x)) (cut (c.foil m l) y) ≤
      flux u + flux u + flux u := by
  have hxy : y ≤ x := sub_nonneg.mp (le_trans (by money only) h)
  rcases le_or_gt y (-C0) with hy|hy
  · rw [(c.cap_foil l).cut_top hy,gap_of_le le_top]
    money only
  rcases lt_or_ge C0 x with hx|hx
  · rw [(c.cap_foil l).cut_bot hx,Hom.map_bot,gap_of_le bot_le]
    money only
  obtain ⟨a,p,ex,-,ha,hx',-⟩ := c.taper_cut hm l (hy.trans_le hxy) hx
  obtain ⟨b,q,ey,hq,hb,-,hy'⟩ := c.taper_cut hm l hy (hxy.trans hx)
  obtain ⟨hab,hpq,hc'⟩ := c.taper_payment hs ha hb hx' hy' h
  rw [ex,ey]
  exact (he a b hab).gap_taper (rows_le u) hpq hq hf hp (hc.trans hc') hl


variable (W : Workshop D s) (i : Fin u.cap) (β : M → ℤ)
    (hβ : ∀ z, |β z| ≤ u.r)
include hβ

private lemma formal_match :
    ∃ rel, Paint.Sharp (W.frameO J i).point rel (wet D.script (W.frameO J i).raw)
        (width u s) (flux u) ∧
      ∀ a b, b ≤ a →
        c.Match (W.frameO J i) (gates D.arena l (u.lvl_dvd _) β) rel
          (cut (c.photo m l) a) (cut (c.photo m l) b) (flux u) := by
  have loc : (W.frameO J i).Localized 0 (width u s) (flux u) (radius u) :=
    Frame.localized_formal J (formal_fits u W.pos i) _ (u.lvl_dvd _)
      (u.j_sized D.large W.pos _) (u.k_sized D.large W.pos) (by money only [W.pos])
  obtain ⟨rel,h₁,h₂⟩ := c.image_match hm _ (bins_dvd u)
    (layoutPattern D.arena l (u.lvl_dvd _) β) (C := u.X)
    (fun w => by show |(β (l.mark w) : ℝ)| ≤ u.r; exact_mod_cast hβ _) (x := 0) loc
  refine ⟨rel,h₁,fun a b hab => ?_⟩
  rw [Pattern.pos_zero] at h₂
  have he : fracture u u.D u.X (radius u) ≤ flux u := by money only
  obtain ⟨U,V,hU,hU',hUV,hX,hY⟩ := h₂ a b hab
  exact ⟨U,V,hU,hU',hUV,hX.trans he,hY.trans he⟩


open Op

private lemma gap_cell (j k : Fin (rows u)) (r : ℝ) :
    gap (((t.tiles W.coarseProbe).cell (t.act (W.testO J l i β)) j k).map
      (cut (c.foil m l) (r - half u k))) (cut (c.foil m l) (r - blur u - half u j)) ≤
      flux u + flux u + flux u := by
  have eqn : (t.tiles W.coarseProbe).cell (t.act (W.testO J l i β)) j k =
      t.act (block W.coarseProbe j * W.testO J l i β * block W.coarseProbe k) := by
    rw [t.act_mul ((rat_block ..).mul (W.testO_good ..).rat) (rat_block ..),
      t.act_mul (rat_block ..) (W.testO_good ..).rat]
    rfl
  rw [eqn]
  rcases lt_or_ge k j with h|h
  · rw [(W.testO_flow ..).zero h,t.act_zero,Hom.zero_map,gap_of_le bot_le]
    money only
  rw [W.testO_eq, ← Frame.twist_block]
  obtain ⟨rel,hl,he⟩ := c.formal_match hm J l W i β hβ
  have hv := W.frameO_valid J i
  refine c.gap_foil hm l W.pos he ?_ (((good_block ..).mul hv.good).mul (good_block ..))
    (((pure_block ..).mul hv.pure).mul (pure_block ..))
    ((W.frameO_flow .. |>.cost h).trans ?_) ?_
  · simp only [half,full,Pi.smul_apply,smul_eq_mul]
    linarith only [tilt_strictAnti.antitone h]

  · rw [depth,depth,← mul_sub,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (fund_pos _ W.pos).le
    simp only [half,full,Pi.smul_apply,smul_eq_mul]
    linarith only [show 0 ≤ blur u by money only]
  · rw [wet_mul _ ((pure_block ..).mul hv.pure) (pure_block ..),
      wet_mul _ (pure_block ..) hv.pure]
    exact (hl.mask_left _).mask_right _


lemma movement_foil : movement t J W l i β (c.foil m l) (half u) ≤ tol u := by
  let z := (blocks t W).add (c.foil m l) (half u)
  let f := t.act (W.testO J l i β)
  have cap : InCap (-r0) r0 z := by
    apply Blocks.mix_cap
    have hr : 2*C0 ≤ r0 := by money only
    intro j
    refine ((c.cap_foil l).shift _).mono ?_ ?_ <;>
      simp only [half,full,Pi.smul_apply,smul_eq_mul] <;>
      linarith only [hr,tilt_large j,tilt_nonpos j]
  have hg (r) : gap (cut (warp f z) r) (cut z (r-blur u)) ≤
      rows u * ((rows u : ℝ) * (flux u + flux u + flux u)) := by
    dsimp only [f,z]
    rw [cut_warp (W.testO_auto t J l i β).bij,Blocks.cut_add,Blocks.cut_add]
    rw [show blocks t W = (t.tiles W.coarseProbe).blocks from rfl]
    refine ((t.tiles W.coarseProbe).gap_glue ..).trans
      ((Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
        c.gap_cell hm J l W i β hβ j k r).trans ?_)
    simp [mul_add]
  refine (dist_of_leakage (neg_le_self (by money only)) (cap.warp f) cap t.rate_cut
    (len_warp _ _) (by money only) hg).trans ?_
  rw [sub_neg_eq_add]
  money only


omit hβ in
lemma comparator_foil {Y} (hy : dist (c.photo m l) Y ≤ 4 * seedErr u) :
    Comparator t J W l Y (c.foil m l) where
  symm := c.symmetric_foil hm l
  motion := c.movement_foil hm J l W
  close := (dist_triangle ..).trans ((add_le_add (c.dist_foil hm l)
    ((dist_clip_le ..).trans hy)).trans (by money only))

end Canvas
end OAI.NumberTheory.ShaFiniteness.Arch
