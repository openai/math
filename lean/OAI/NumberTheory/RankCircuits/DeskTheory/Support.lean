module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Liquidity

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

/-- Collapsed test is free at non-archimedean and cold prices. -/
lemma cost_collapse_na (C : Costs S K) [Finite α] [Nonempty α]
    {x : Config S K α} {v : Flavor K} (hv : v.NA)
    (hx : x.Valid) {f : α → β} (hh : x.Holds 0 f)
    (T : Config S K β) :
    C.cost v (x + pull f (scale 0 T)) = C.cost v x := by
  induction T using Config.induction_on generalizing x with
  | zero => simp
  | add u g ih ik =>
    rw [map_add, map_add, ← add_assoc]
    exact (ik (hx.add ((good_pull _).mpr (good_collapse u))) hh.add).trans (ih hx hh)
  | record p g =>
    rw [scale_record, Scene.zero_smul_site, pull_record]
    exact C.free _ hx (hh.comp g)
  | mask b g =>
    rw [scale_mask, zero_mul, zero_mul, pull_mask, C.mask_zero hv hx]
    exact C.free _ hx (hh.comp g)

namespace Reel

variable [Finite Ω] [Nonempty Ω] {x : Reel C Ω α} {T U : Config S K α}

lemma Stock.collapse_na (hx : x.Stock) {v : Flavor K} (hv : v.NA)
    (T : Config S K α) (hU : U.Good) :
    x.price v (Config.scale 0 T + U) = x.price v U := by
  apply hx.roll.eq_raw v ((good_collapse T).add hU) hU
  filter_upwards [Clock.eventually_ge 0] with s hs
  rw [trial_cfg, map_add, add_comm (pull _ (Config.scale 0 T)), ← add_assoc]
  exact cost_collapse_na C hv (hx.trial_valid hU hs) (hx.ported hs).add T

lemma Stock.inc_push (hx : x.Stock) (v : Flavor K)
    {V W : Config S K α} (p : Push T V W) (hT : T.Good) (hV : V.Good) (hU : U.Good) :
    x.price v (W + U) ≤ x.price v (T + U) + x.price .cold V := by
  have h := hx.price_push v (hT.add hU) (hV.add (good_collapse U))
    (p.add (Push.stationary U))
  rwa [hx.roll.collapse hx.ported hV] at h

lemma Stock.inc_na (hx : x.Stock) {v : Flavor K} (hv : v.NA)
    (hT : T.Good) (hU : U.Good) :
    x.price v (T + U) ≤ x.price v U + x.price .cold T := by
  have p := Push.along T le_rfl zero_le_one
  rw [zero_add,scale_one] at p
  have h := hx.inc_push v p (good_collapse T) hT hU
  rwa [hx.collapse_na hv T hU] at h

lemma Stock.up_na (hx : x.Stock) {v : Flavor K} (hv : v.NA) (hT : T.Good) :
    x.up v T ≤ x.price .cold T :=
  sub_le_iff_le_add'.mpr (by simpa using hx.inc_na hv hT good_zero)

/-- Upgrade by the test T, promoting after installation. -/
def upgrade (x : Reel C Ω α) (T : Config S K α) := (x.attach T).promote

def loss (x : Reel C Ω α) (T : Config S K α) := x.e - (x.upgrade T).e

@[simp] lemma upgrade_port : (x.upgrade T).port = x.port := rfl

lemma Stock.upgrade (hx : x.Stock) (hT : T.Good) : (x.upgrade T).Ready :=
  (hx.attach hT).promote

lemma Stock.upgrade_ext (hx : x.Stock) (hT : T.Good) : Extension x (x.upgrade T) id :=
  (hx.attach_ext hT).trans (hx.attach hT).promote_ext

lemma Stock.loss_nonneg (hx : x.Stock) (hT : T.Good) : 0 ≤ x.loss T :=
  sub_nonneg.mpr ((hx.upgrade_ext hT).H hx.roll (hx.upgrade hT).roll id)

lemma Stock.upgrade_e (hx : x.Stock) (hT : T.Good) :
    (x.upgrade T).e = (x.attach T).e :=
  (hx.attach hT).promote_e

lemma Stock.upgrade_base (hx : x.Stock) (v : Flavor K) (hT : T.Good) (hU : U.Good)
    {s : ℝ} (hs : 0 ≤ s) :
    (x.upgrade T).price v U ≤ x.price v (Config.scale s T + U) - s * x.price .cold T :=
  ((hx.attach hT).promote_price v hU).trans (hx.attach_upper v hT hU hs)

lemma Stock.upgrade_na (hx : x.Stock) {v : Flavor K} (hv : v.NA)
    (hT : T.Good) (hU : U.Good) : (x.upgrade T).price v U ≤ x.price v U := by
  apply (hx.upgrade_base v hT hU le_rfl).trans
  rw [hx.collapse_na hv T hU, zero_mul, sub_zero]

namespace Ready

variable (hx : x.Ready)
include hx

lemma upgrade_cap (hT : T.Good) : hx.cap ≤ (hx.upgrade hT).cap :=
  (hx.upgrade_ext hT).cap _ _

lemma moved (v : Flavor K) (hT : T.Good) {d : ℝ} (hd : 0 ≤ d) :
    x.price v (T + send d id) = x.price v (shift (-d) T) + d * x.e := by
  rw [add_comm, ← hx.move hd v ((good_shift (-d)).mpr hT), shift_shift,
    neg_add_cancel, shift_zero]

private lemma neg_limit (hT : T.Good) {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun t => x.price .cold (shift (-u) (scale t T)) - t * x.price .cold T)
      atTop (𝓝 (-(u * x.loss T))) := by
  have h := (hx.attach_tendsto .cold hT (good_send (f := id) (d := u))).sub_const (u*x.e)
  rw [(hx.attach hT).send_price id hu] at h
  rw [loss,hx.upgrade_e hT,mul_sub,neg_sub]
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [hx.moved .cold (hT.scale ht) hu]
  ring

/-- Support price inequality. The upgrade loss behaves like a subgradient
for the shift cost of T. -/
lemma support (v : Flavor K) (hT : T.Good) (hU : U.Good)
    {s : ℝ} (hs : 0 ≤ s) (u : ℝ) :
    (x.upgrade T).price v U ≤
      x.price v (shift u (scale s T) + U) - s * x.price .cold T - u * x.loss T := by
  rcases le_total 0 u with hu | hu
  · rw [sub_eq_add_neg _ (u*_)]
    apply ge_of_tendsto ((hx.neg_limit hT hu).const_add _)
    filter_upwards [eventually_ge_atTop 0] with t ht
    have p := (Push.along T hs ht).shift u (-u)
    rw [add_neg_cancel, shift_zero] at p
    have q := hx.inc_push v p ((good_shift _).mpr (hT.scale hs))
      ((good_shift _).mpr (hT.scale ht)) hU
    exact (hx.upgrade_base v hT hU (add_nonneg hs ht)).trans
      ((sub_le_sub q le_rfl).trans (by apply le_of_eq; ring))
  · have hd := neg_nonneg.mpr hu
    apply ((hx.attach hT).promote_bound v hU hd).trans
    apply (sub_le_sub (hx.attach_upper v hT
      (good_send.add ((good_shift _).mpr hU)) hs) le_rfl).trans
    apply le_of_eq
    rw [add_comm (send (-u) id), ← add_assoc, hx.moved v
      ((hT.scale hs).add ((good_shift _).mpr hU)) hd, neg_neg, map_add,
      shift_shift, neg_add_cancel, shift_zero, loss, hx.upgrade_e hT]
    ring

lemma slope (hT : T.Good) (u : ℝ) :
    x.price .cold T + u * x.loss T ≤ x.price .cold (shift u T) := by
  have h := hx.support .cold hT good_zero zero_le_one u
  rw [(hx.upgrade hT).roll.cold_zero, add_zero, scale_one, one_mul] at h
  linarith only [h]

lemma upgrade_record (v : Flavor K) (p : S.Site) (f : α → β) (hU : U.Good) :
    (x.upgrade (record p f)).price v U ≤ x.price v U := by
  apply (hx.upgrade_base v good_record hU le_rfl).trans
  rw [scale_record, Scene.zero_smul_site, ← Scene.core_zero, hx.send_zero v hU,
    zero_mul, sub_zero]

lemma flank_liquid (p : S.Site) (f : α → β) {t : Arch K → Config S K α}
    (ht : ∀ w, (t w).Good) :
    (hx.upgrade (good_record (p := p) (f := f))).liquid t ≤ hx.liquid t :=
  hx.liquid_compare _ (hx.upgrade_cap good_record)
    (fun _ => hx.upgrade_record _ _ _ good_zero)
    (fun w => hx.upgrade_record _ _ _ (ht w))

end Ready
end Reel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
