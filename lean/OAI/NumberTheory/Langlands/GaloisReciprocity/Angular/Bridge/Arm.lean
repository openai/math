module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Draft
import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.BoxRibbon
import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.SlotLaw.CrossCrop
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.PixelCrop
import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotPay
import OAI.NumberTheory.Langlands.GaloisReciprocity.Split.SplitOps
import OAI.Analysis.Langlands.Growth.Tropical

/-!
# Applying drafts across a box

A pitch box is the disjoint union of two parts; on each part, crop
the draft from a covering ribbon band in its native ranking and
compare it with the requested readings from the box.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular

open Real Tiles Tiles.Stage BoxRibbon

variable {K : Sky} {S : Static} {F : Surface K S} {C : Climate S} {c : Tempo}

namespace Bridge

variable {a n : ℕ} {T : ℝ}

section

variable {f : Frame c K} (h : Bridge F C f a n)
include h

private lemma large : c.k ≤ a := h.red.larger.le

private lemma time (he : c.T = 4*T) : 10 ≤ T := by
  have := h.big.Tpos
  have ht : 0 < T := by linarith
  tropical [h.big.stock, ht, he]

private lemma err_fee (he : c.T = 4*T) (x : ℝ) (hx : 0 ≤ x) :
    a * √(c.T / log n) + 10 * (c.M ^ 20000 * (√(c.T / log n) + x))
      ≤ ((1000 * a : ℕ) : ℝ) * (√(T / log n) + x) := by
  tropical [he,h.time he,h.one,h.large,hx,c.cast_k,h.big.start]

variable [NeZero n]

private lemma precision :
    1/(n:ℝ)^3 + exp (-c.P) ≤ 1/n := by
  have np : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hn : 2 ≤ (n:ℝ) := by
    rw [← exp_log np]
    exact (add_one_le_exp _).trans' (by linarith [h.one])
  have e : 3 * log n ≤ c.P := by
    rw [Tempo.P, show (3:ℝ) = (3:ℕ) by norm_num, exp_nat_mul]
    tropical [h.big.stock, h.one, h.hi]
  have g : (n:ℝ)^3 ≤ exp c.P := by
    rwa [← exp_log np, ← exp_nat_mul, exp_le_exp]
  rw [exp_neg]
  tropical [hn,g]

variable {spool D : Alphabet} {read : (Fin c.r → ℝ) → Port D (Square.both c.r n)}
variable {s : Side} {b : Pitch.Box} {R : ℝ}

omit [NeZero n] in
private lemma pay_crop (t : Side) {A : Alphabet} (hr : Radius c R)
    (u : (F.slot (cover b f.ribbon s)).Flag A) (hu : u.InRange (-R) R)
    (fee : (F.fee _).pay u ≤ ↑((band b f.ribbon s).vol s * rate b c R ^ 20000)) :
    (F.fee _).toll R ((F.crop (starts b f.ribbon s t)).flag u)
      ≤ ↑(vol b * rate b c R ^ 50000) := by
  let B := band b f.ribbon s
  let X := f.X s B
  let Y := part b f.ribbon t
  have hb : B.Good := good ..
  have ht : (F.fee X).total ≤ B.vol s * rate b c 0 :=
    (h.toSetup.slope hb s).total_le
  apply (h.toSetup.slot.toll_crop_cross _ (regular b h.toSetup t) (h.toSetup.reg hb s)
    hr.pos.le hu).trans
  rw [Fee.toll]
  refine (add_le_add (add_le_add fee le_rfl) le_rfl).trans ?_
  rw [← EReal.coe_add, ← EReal.coe_add]
  apply EReal.coe_le_coe
  have fin := h.big.finance hb s hr.pos.le
  rw [band_rate, band_rate] at fin
  tropical [hr.pos, fin, ht, (F.fee X).total_nonneg, mass_prod b h.toSetup s,
    volume b f.ribbon s, energy b h.toSetup t, Y.energy_nonneg, X.mass_nonneg, X.otherMass_nonneg]

private lemma on_part (he : c.T = 4*T)
    {α β : K.Z → Fin c.r → ℝ} (ha : f.Aims α β) (draft : f.Draft F C s a spool read)
    (hb : FitsBox T b) (hr : Radius c R) (t : Side)
    (p : Pixel (Pitch.box K t b)) (d : p.pane → Fin c.r → ℝ)
    (hd : ∀ i z, (p.shape i).thick z ≠ 0 → ∀ j,
      |d i j - (if s = .low then α else β) z j| ≤ 1/(n:ℝ)^3) :
    let v := p.paint F (fun i ↦ S.run (.left _ spool) (C.tag (read (d i)) (1/√(log n))))
    ∃ y, (y : (F.slot (part b f.ribbon t)).Flag _).InRange (-R) R ∧
      (F.fee _).toll R y ≤ ↑(vol b * rate b c R ^ 50000) ∧
      (0 < (part b f.ribbon t).mass →
        dist ((F.res (mask b f.ribbon t)).flag v) y ≤
          ((1000*a : ℕ) : ℝ) * (√(T / log n) + R⁻¹)) := by
  let B := band b f.ribbon s
  let Y := part b f.ribbon t
  let m := starts b f.ribbon s t
  have ok : FitsBand c.T B := he.symm ▸ fits b f.ribbon hb (h.time he) s
  obtain ⟨x, ⟨u, hu, hpay, herr⟩, near⟩ := draft B ok R hr
  intro v
  refine ⟨_, (F.crop m).flag_inRange hu, h.pay_crop t hr u hu hpay, fun hy ↦ ?_⟩
  refine (dist_triangle _ ((F.crop m).flag ((f.pix s B).paint F x)) _).trans ?_

  refine (add_le_add ?_ ?_).trans (h.err_fee he _ (inv_nonneg.mpr hr.pos.le))
  · unfold v Surface.res
    rw [Pixel.crop_paint _ h.toSetup.slot, Pixel.crop_paint _ h.toSetup.slot]
    refine Pixel.dist_paint_cross _ h.toSetup.slot _ _ _ (by positivity) ?_
    intro i j z hi hj
    have hn := Y.thick.nonneg z
    erw [Pixel.crop_thick] at hi hj
    have z1 : (p.shape i).thick z ≠ 0 :=
      fun e ↦ hi ((congrArg (min _) e).trans (min_eq_right hn))
    have z2 : ((f.pix s B).shape j).thick z ≠ 0 :=
      fun e ↦ hj ((congrArg (min _) e).trans (min_eq_right hn))
    refine near _ _ (fun l ↦ ?_)
    have e := ha.close s B ok j z z2 l
    rw [abs_sub_comm] at e
    exact (abs_sub_le ..).trans ((add_le_add (hd i z z1 l) e).trans h.precision)
  · apply (h.toSetup.slot.dist_crop_cross m (f.ribbon.short ok.toGood _) hy
      (.of_forall fun z ↦ (compare b f.ribbon s t z).2) _ _).trans
    exact mul_le_mul_of_nonneg_left herr (by norm_num)

end

variable {f : Bool → Frame c K} (hf : (f false).ribbon.carrier = (f true).ribbon.carrierᶜ)
variable {α β : K.Z → Fin c.r → ℝ}

include hf

private lemma cheap [NeZero n] (h : ∀ i, Bridge F C (f i) a n)
    (he : c.T = 4*T) (ha : ∀ i, (f i).Aims α β)
    {s : Side} {spool D : Alphabet} {read : (Fin c.r → ℝ) → Port D (Square.both c.r n)}
    (draft : ∀ i, (f i).Draft F C s a spool read) :
    Square.Cheap F C n (if s = .low then α else β) (1000*a) T spool read := by
  intro b hb t p d hd R hr X tag
  let g := (f true).ribbon
  let v := p.paint F (fun i ↦ S.run (.left _ spool) (C.tag (read (d i)) (1/√(log n))))
  let q : Pixel X := {
    pane := Bool
    shape := fun i ↦ part b (f i).ribbon t
    partition := partition b (g := fun i ↦ (f i).ribbon) hf t
  }
  have setups := fun i ↦ (h i).toSetup
  have sl := (setups true).slot
  have big := (setups true).big
  have rr : Radius c R :=
    ⟨hr.1,hr.2.trans (exp_le_exp.mpr (by linarith [big.Tpos]))⟩
  choose y hy fee err using fun i ↦ (h i).on_part he (ha i) (draft i) hb rr t p d hd
  let sq := q.split sl
  let z := sq.paste y
  have hz : z.InRange (-R) R := sq.paste_inRange _ hy
  refine ⟨z,hz,?_,?_⟩

  · apply (sl.toll_le_proj q.partition (box_regular b hf setups t)
      (fun i ↦ regular b (setups i) _) (by linarith [rr.pos]) hz).trans
    have proj (i) : (F.proj q.partition i).flag z = y i := sq.flag_paste y _
    rw [Fintype.sum_bool, proj, proj]
    refine (add_le_add (add_le_add (fee _) (fee _)) le_rfl).trans ?_
    rw [← EReal.coe_add, ← EReal.coe_add]
    apply EReal.coe_le_coe
    have costs := big.finance (good b g s) s rr.pos.le
    rw [band_rate] at costs
    apply le_trans _ (price_bound b big ((h true).large.trans (by omega)) rr.pos.le)
    tropical [rr.pos,costs,X.mass_nonneg,X.otherMass_nonneg,box_prod b hf setups t,vol_pos b]
  · rw [show (F.slot X).run (.left _ spool) tag = v from (p.paint_run sl _ _).symm]
    have := rr.pos
    apply q.dist_le_of_proj sl (by positivity)
    intro i hi
    rw [show (q.proj F i).flag z = y i from sq.flag_paste y _]
    exact err i hi

lemma arm (hs : ∀ i, Setup F C (f i)) (he : c.T = 4*T)
    (red : Reduction c.k c.r a) (ha : ∀ i, (f i).Aims α β)
    (deep : ∀ i, (f i).Deep F C) :
    Armed F C α β (1000*a) T := by
  intro n _ lo hi
  have hc := (hs true).big.Tpos
  have ht : 0 < T := by linarith
  have h (i) : Bridge F C (f i) a n := {
    toSetup := hs i
    deep := deep i
    red := red
    lo := by tropical [he,ht,lo]
    hi := hi.trans (exp_le_exp.mpr (by linarith))
  }
  choose B row col using fun i ↦ (h i).drafts (ha i).low
  let spool := (B true).prod (B false)
  have port (i) : Nonempty (Port (B i) spool) := by
    cases i
    · exact ⟨.right ..⟩
    · exact ⟨.left ..⟩
  exact ⟨spool,
    cheap hf h he ha (fun i ↦ (row i).extend (hs i).slot (port i).some),
    cheap hf h he ha (fun i ↦ (col i).extend (hs i).slot (port i).some)⟩

end Bridge

end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
