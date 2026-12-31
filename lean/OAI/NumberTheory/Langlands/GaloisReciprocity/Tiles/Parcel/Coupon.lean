module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.PackKit
import OAI.NumberTheory.Langlands.GaloisReciprocity.Defect
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.PayOps
import OAI.NumberTheory.Langlands.CAT0Sector
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.GaussianClip

/-!
# Labels for real calculation of expenses

A coefficient on a flag controls its proxy range and error as
well as payment budget relative to one book. Increasing coefficient
is harmless; the rules are linear and in particular support very
long midpoint iterations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel

open Real Stage Logic.Langlands.Pulse


section

variable {S : Static} {X : Screen S} {A B : Alphabet}

/-- A coupon of a certain coefficient. -/
structure Coupon (fee : Fee X) (cap book c : ℝ) (x : X.Flag A) : Prop where
  nonneg : 0 ≤ c
  budget : 0 ≤ book
  proxy (r : ℝ) (lo : 1 ≤ r) (hi : r ≤ cap) :
    ∃ y : X.Flag A,
      y.InRange (-(c*r)) (c*r) ∧
      dist x y ≤ c / r ∧
      fee.pay y ≤ ↑(c*book : ℝ)

lemma lip_plus {R : Rack} (x y z w : R.Flag A) :
    dist (x+y) (z+w) ≤ dist x z + dist y w := by
  simpa only [Score2.coneAdd_eq] using dist_coneAdd_le x y z w

open _root_.MeasureTheory in
lemma dist_zero_bound {R : Rack} {x : R.Flag A} {a : ℝ} (h : x.InRange (-a) a)
    (ha : 0 ≤ a) : dist x 0 ≤ a := by
  apply le_of_sq_le_sq _ ha
  change x.toScore.d2 0 ^ 2 ≤ _
  rw [Score.d2_zero_sq, Score.pair_self_eq_integral]
  refine (integral_mono_ae h.l2 (integrable_const (a^2)) ((x.toScore.ae_mem_iff.mpr h).mono
    fun z hz => sq_le_sq' hz.1 hz.2)).trans ?_
  rw [integral_const, smul_eq_mul, Score.law_real_univ, R.rk_top]
  exact mul_le_of_le_one_left (sq_nonneg _) R.rank_le_one

open _root_.MeasureTheory in
lemma mean_bound {R : Rack} {x : R.Flag A} {a : ℝ} (h : x.InRange (-a) a)
    (ha : 0 ≤ a) : x.mean ≤ a := by
  refine (integral_mono_ae h.l2.l1 (integrable_const a) ((x.toScore.ae_mem_iff.mpr h).mono
    fun z hz => hz.2)).trans ?_
  rw [integral_const, smul_eq_mul, Score.law_real_univ, R.rk_top]
  exact mul_le_of_le_one_left ha R.rank_le_one

namespace Coupon
variable {fee : Fee X} {cap book c d : ℝ} {x z : X.Flag A}

lemma mono (h : Coupon fee cap book c x) (e : c ≤ d) :
    Coupon fee cap book d x := by
  refine ⟨h.nonneg.trans e,h.budget,fun r l u => ?_⟩
  obtain ⟨y,b,t,p⟩ := h.proxy r l u
  have pos := zero_le_one.trans l
  have m := mul_le_mul_of_nonneg_right e pos
  exact ⟨y,b.mono (neg_le_neg m) m,t.trans (div_le_div_of_nonneg_right e pos),
    p.trans (EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_right e h.budget))⟩

lemma dist_zero (h : Coupon fee cap book c x) (hc : 1 ≤ cap) :
    dist x 0 ≤ 2*c := by
  obtain ⟨y,b,t,-⟩ := h.proxy 1 le_rfl hc
  rw [mul_one] at b
  rw [div_one] at t
  rw [two_mul]
  exact (dist_triangle x y 0).trans (add_le_add t (dist_zero_bound b h.nonneg))

lemma run (h : Coupon fee cap book c x) (f : Port A B) :
    Coupon fee cap book c (X.run f x) := by
  refine ⟨h.nonneg,h.budget,fun r l u => ?_⟩
  obtain ⟨y,b,t,p⟩ := h.proxy r l u
  exact ⟨X.run f y, X.run_inRange f b, by simpa, by simpa⟩

lemma add (h : Coupon fee cap book c x) (g : Coupon fee cap book d z) :
    Coupon fee cap book (c+d) (x+z) := by
  refine ⟨add_nonneg h.nonneg g.nonneg,h.budget,fun r l u => ?_⟩
  obtain ⟨y,b,t,p⟩ := h.proxy r l u
  obtain ⟨y',b',t',p'⟩ := g.proxy r l u
  refine ⟨y+y',?_,?_,?_⟩
  · rw [add_mul, neg_add]
    exact b.add b'
  · rw [add_div]
    exact (lip_plus ..).trans (add_le_add t t')
  · rw [add_mul, EReal.coe_add]
    exact (fee.pay_add_le b.bounded b'.bounded).trans (add_le_add p p')

lemma scale (h : Coupon fee cap book c x) {s : ℝ} (hs : 0 ≤ s) :
    Coupon fee cap book (s*c) (x.scale s) := by
  refine ⟨mul_nonneg hs h.nonneg,h.budget,fun r l u => ?_⟩
  obtain ⟨y,b,t,p⟩ := h.proxy r l u
  refine ⟨y.scale s,?_,?_,?_⟩
  · rw [mul_assoc, ← mul_neg]
    exact b.scale hs
  · rw [← Score2.dilate_eq, ← Score2.dilate_eq, dist_dilate x y hs, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left t hs
  · rw [fee.pay_scale _ hs, mul_assoc, EReal.coe_mul]
    exact mul_le_mul_of_nonneg_left p (by exact_mod_cast hs)

/-- A Gaussian play. -/
lemma climate (fee : Fee X) {C : Climate S} (hc : C.Valid)
    (p : cap * fee.total ≤ book) (lo : 1 ≤ cap)
    (z : EN.State C.G A) :
    Coupon fee cap book (1 + Climate.clipConst * dist (C.embed z) 0 ^ 2)
      (X.play (C.embed z)) := by
  have one : 1 ≤ 1 + Climate.clipConst * dist (C.embed z) 0 ^ 2 :=
    le_add_of_nonneg_right (mul_nonneg Climate.clipConst_nonneg (sq_nonneg _))
  have bb : 0 ≤ book :=
    (mul_nonneg (zero_le_one.trans lo) fee.total_nonneg).trans p
  refine ⟨zero_le_one.trans one,bb,fun r l u => ?_⟩
  have pos := zero_lt_one.trans_le l
  let y := (C.embed z).clip (-r) r
  have b : y.InRange (-r) r := Score.inRange_clip _ (by linarith)
  have le := le_mul_of_one_le_left pos.le one
  refine ⟨X.play y, X.play_inRange (b.mono (neg_le_neg le) le),?_,?_⟩
  · rw [X.dist_play]
    exact (mul_le_of_le_one_left dist_nonneg X.rank_le_one).trans ((hc.clip_embed z pos).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) pos.le))
  · rw [fee.pay_play, EReal.coe_le_coe_iff]
    refine le_trans ?_ (le_mul_of_one_le_left bb one)
    exact le_trans (mul_le_mul_of_nonneg_right ((mean_bound b pos.le).trans u) fee.total_nonneg) p

end Coupon
end

section
variable [Scope] [Clock] [Tick]

/-- Common budget. -/
def book (K : ℕ) (L : Mill) (s : Side) (b : Band) :=
  b.cost s K cap + cap * (L.fee s b).total

abbrev Ticket (K : ℕ) {L : Mill} {s : Side} {b : Band} {A : Alphabet} (c : ℝ)
    (x : (L.slot s b).Flag A) :=
  Coupon (L.fee s b) cap (book K L s b) c x

variable {s : Side} {b : Band}

lemma book_ge (K : ℕ) (L : Mill) (hb : b.Good) :
    cap * (L.fee s b).total ≤ book K L s b :=
  le_add_of_nonneg_left (mul_nonneg (hb.vol_pos s).le (pow_nonneg
    (div_nonneg (by linarith [cap_ge]) hb.wp.le) _))

lemma ticket {M : Mission} {L : Stage M} {K : ℕ} {F : ℝ} {A : Alphabet}
    {x : (L.slot s b).Flag A} (h : L.Budget K F s b x) (hb : b.Good) (hc : cap ≤ exp F) :
    Ticket K (1+K : ℝ) x := by
  have one : 1 ≤ (1+K : ℝ) := by simp
  have bill := mul_nonneg (zero_le_one.trans cap_ge) (L.fee s b).total_nonneg
  have bb := bill.trans (book_ge K _ hb)
  refine ⟨zero_le_one.trans one,bb,fun r l u => ?_⟩
  obtain ⟨y,m,t,d⟩ := h r ⟨l,u.trans hc⟩
  have pos := zero_le_one.trans l
  have le := le_mul_of_one_le_left pos one
  refine ⟨y,m.mono (neg_le_neg le) le,
    d.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) pos),?_⟩
  refine (le_add_of_nonneg_right ?_).trans (t.trans (EReal.coe_le_coe_iff.mpr ?_))
  · exact_mod_cast mul_nonneg pos (L.fee s b).total_nonneg
  · refine le_trans ?_ (le_mul_of_one_le_left bb one)
    refine le_trans ?_ (le_add_of_nonneg_right bill)
    unfold Band.cost
    have := hb.vol_pos s; have := hb.wp
    gcongr

end

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
