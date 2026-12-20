module

public import OAI.NumberTheory.RankCircuits.Aero.Bias

/-! # PF menu of script plays -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField
open scoped Pointwise

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {n : ℕ}


variable [NumberField K] [Finite α]

def wind (f : α → 𝓞 K) :=
  (gust_exists (NormedField.toAbsoluteValue ℂ) (fun σ : Arch K => fun a => σ (f a))).choose

lemma wind_nn (f : α → 𝓞 K) : 0 ≤ wind f := (gust_exists ..).choose_spec.1

lemma wind_gust (f : α → 𝓞 K) (σ : Arch K) :
    Gust (NormedField.toAbsoluteValue ℂ) (fun a => σ (f a)) (wind f) :=
  (gust_exists _ (fun σ : Arch K => fun a => σ (f a))).choose_spec.2 σ

def Mesh.fees (M : Mesh) : Fees K where
  fee b f := wind f * M.span b f
  nonneg _ _ := mul_nonneg (wind_nn _) (M.span_pos ..).le

variable [Nonempty α]

namespace Truss
variable {T : Truss K α}

omit [NumberField K] in
lemma fees_show (p : T.Pos S) (f : Fees K) :
    f.total (showAt p) = ∑ i, f.fee (T.band i) (T.read i) := by
  simp [Fees.total,showAt]

  generalize (Finset.univ : Finset T.I) = s
  induction s using Finset.induction_on <;> simp [*]; rfl


lemma Script.bill (p : T.Pos S) (s : Script T n) (ht : 0 ≤ s.t)
    (h : T.Separates) (σ : Arch K) (x : s.X) :
    ‖σ (s.tensor x)‖ ≤ Real.exp (s.t * (s.M.fees.total (showAt p) * n)) := by
  rw [fees_show, Finset.sum_mul,Finset.mul_sum,Real.exp_sum]
  change ‖extend σ (s.entry x)‖ ≤ _
  rcases s.entry_cases h x with h | ⟨a,h⟩
  · rw [h,map_zero,norm_zero]; positivity
  rw [h,response,map_prod,norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => ?_)
  rw [map_brick]
  have hg : 0 ≤ s.gap i := (s.M.span_pos ..).le
  have hp : 0 ≤ s.plus i := cutP_nn hg _
  refine ((wind_gust (T.read i) σ).brick_le a (batch_le _ (mul_nonneg hp ht)) _).trans ?_
  apply Real.exp_le_exp.mpr
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (cutP_le hg (s.o i)) ht)
    (wind_nn (T.read i))).trans ?_
  change _ ≤ s.t * (wind (T.read i) * s.gap i * n)
  exact le_of_eq (by ring)


def Election.card (e : Election T n) (hn : 0 < n) (p : T.Pos S)
    (hp : (showAt p).Valid) : PF.Card S K where
  D := T.Leg
  round t := (e.script t).round ((sep_iff p).mp hp.sep)
  site := seat p
  rate := (n : ℝ)⁻¹
  score t := - (e.script t).rent p / n
  bill := e.M.fees.total (showAt p)
  pos := by positivity
  nonneg := by rw [fees_show]; exact Finset.sum_nonneg (fun _ _ => Fees.nonneg ..)
  arch := .of_forall fun t σ x => by
    rw [div_inv_eq_mul]
    exact (e.script t).bill p (Nat.cast_nonneg t) ((sep_iff p).mp hp.sep) _ _
  format := e.format
  leg d hd := by
    rcases d with r | i | i
    · exact ⟨_,.of_forall fun t => e.leg_record t r⟩
    · exact (hd ⟨_,rfl⟩).elim
    · exact (hd ⟨_,rfl⟩).elim
  upper := by
    intro L _ σ v na k h P
    have hk : 0 ≤ k := by cases h <;> positivity
    obtain ⟨C,hC⟩ := boxes_bound P σ e.M hk n hp.good
    refine ⟨C / n, hC.mono fun i hi => ?_⟩
    have h' := hi _ ((e.script i.t).act_mem ..)
    rw [Script.cost_act _ ((sep_iff p).mp hp.sep),EReal.coe_le_coe_iff] at h'
    rw [← div_eq_inv_mul,← add_div,add_comm,← sub_eq_add_neg]
    exact div_le_div_of_nonneg_right h' (Nat.cast_nonneg _)


def menu (M : Mesh) (hn : 0 < n) (p : T.Pos S) (hp : (showAt p).Valid) : PF.Menu S K where
  I := T.I → Pick n
  floor := 0
  card o := (Election.mk M o).card hn p hp


variable (M : Mesh) (hn : 0 < n) (p : T.Pos S) (hp : (showAt p).Valid)
variable (σ : K →+* L) {v : AbsoluteValue L ℝ} {na : Bool} {k} (i : PF.State S v na k)


def Script.cashOut (s : Script T n) : ℝ :=
  i.price.real (s.layout.map (seat p)) (σ ∘ s.tensor)

lemma play_face (o : T.I → Pick n) :
    ((menu M hn p hp).card o).play σ i =
      ((Script.mk M o i.t).cashOut p σ i - (Script.mk M o i.t).rent p) / n := by
  rw [sub_eq_add_neg,add_comm,add_div,div_eq_inv_mul _ _]
  -- possibly first div
  simp only [menu, Election.card,Election.script,Script.round,Script.cashOut,PF.Card.play,
    PF.Round.cost,div_eq_inv_mul]



private lemma transfer_max {I J : Type*} (play : I → ℝ) (offer : I → J)
    {s : Set J} {value : J → EReal} {n a : ℝ} (hn : 0 < n)
    (ha : IsGreatest (value '' s) ↑(n * a))
    (hs : s = Set.range offer)
    (he : ∀ i, value (offer i) = ↑(n * play i)) :
    IsGreatest (Set.range play) a := by
  subst s
  constructor
  · obtain ⟨_,⟨i,rfl⟩,h⟩ := ha.1
    exact ⟨i,mul_left_cancel₀ hn.ne' (EReal.coe_eq_coe_iff.mp ((he i).symm.trans h))⟩
  rintro _ ⟨i,rfl⟩
  exact le_of_mul_le_mul_left (EReal.coe_le_coe_iff.mp ((he i).ge.trans
    (ha.2 ⟨_,⟨i,rfl⟩,rfl⟩))) hn

lemma play_max (m : Market S.Site L)
    (he : ∀ {X} [Finite X] (l : Layout S.Site X) f, m.q.real l f = i.price.real l f) :
    IsGreatest (Set.range fun o => ((menu M hn p hp).card o).play σ i)
      (peak m σ M n i.t (showAt p)) := by
  have hn' : (0:ℝ) < n := by positivity
  refine transfer_max (I:=T.I → Pick n) _ (fun o => (Script.mk M o i.t).act m σ p)
    hn' (peak_max (P:=m) (σ:=σ) (M:=M) (t:=i.t) hn hp.sep) (acts ..) (fun o => ?_)
  rw [play_face,mul_div_cancel₀ _ hn'.ne',Script.cost_act _ ((sep_iff p).mp hp.sep), he,Script.cashOut]


lemma play_peak (m : Market S.Site L)
    (he : ∀ {X} [Finite X] (l : Layout S.Site X) f, m.q.real l f = i.price.real l f) :
    (menu M hn p hp).play σ i = peak m σ M n i.t (showAt p) := by
  have h := play_max M hn p hp σ i m he
  apply le_antisymm
  · exact PF.Menu.play_le _ _ _ (peak_nn hn hp.sep) (fun _ => h.2 (Set.mem_range_self _))
  obtain ⟨o,g⟩ := h.1
  rw [←g]
  exact PF.Menu.card_le ..


lemma play_pay_le :
    ((menu M hn p hp).pay 1).play σ i ≤ (menu M hn p hp).play σ i +
      M.fees.total (showAt p) := by
  apply PF.Menu.play_le
  · exact (PF.Menu.floor_le (menu M hn p hp) σ i).trans (le_add_of_nonneg_right
      (((menu M hn p hp).card (fun _ => none)).nonneg))
  intro o
  refine le_trans ?_ (add_le_add (PF.Menu.card_le (menu M hn p hp) _ _ o) le_rfl)
  simp only [menu,Election.card]
  simp [PF.Menu.pay,PF.Card.pay,PF.Card.play,add_right_comm]


lemma play_scale_card {r : ℝ} (hr : 0 < r) (hp' : (showAt (magnify p r)).Valid)
    (o : T.I → Pick n) :
    ((menu M hn (magnify p r) hp').card o).play σ i =
      r * (((menu M hn p hp).scale r hr).card o).play σ i := by
  simp only [PF.Menu.scale,PF.Card.play,PF.Card.scale,menu,Election.card,
    Script.rent_magnify,seat_magnify p hr.le]
  rw [mul_add, mul_div_assoc',mul_neg, ← mul_assoc r (_/_), mul_div_cancel₀ _ hr.ne']


lemma play_scale {r : ℝ} (hr : 0 < r) (hp' : (showAt (magnify p r)).Valid) :
    (menu M hn (magnify p r) hp').play σ i =
      r * ((menu M hn p hp).scale r hr).play σ i := by
  apply le_antisymm
  · apply PF.Menu.play_le
    · exact mul_nonneg hr.le (((menu M hn p hp).scale r hr).floor_le σ i)
    intro o
    rw [play_scale_card M hn p hp σ i hr]
    exact mul_le_mul_of_nonneg_left (PF.Menu.card_le ..) hr.le
  rw [← le_div_iff₀' hr]
  apply PF.Menu.play_le
  · exact div_nonneg ((menu M hn _ hp').floor_le σ i) hr.le
  intro o
  rw [le_div_iff₀' hr,← play_scale_card M hn p hp σ i hr hp']
  exact PF.Menu.card_le ..
