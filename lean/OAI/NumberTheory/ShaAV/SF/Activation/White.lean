module

public import OAI.NumberTheory.ShaAV.SF.Activation.Uncolored
public import OAI.NumberTheory.ShaAV.SF.Activation.Day

/- Modified from ShaFiniteness.Activation.White; see also credits in ShaFiniteness. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Activation.SceneV

open OAI.NumberTheory.RankCircuits EC OAI.NumberTheory.HeckeWeil.AR

variable [TapeTheory] [FlagTheory.{1}]
variable {u : ParamV} {d : ActDataV u} (c : SceneV d)

lemma fixed_target {g} (h : g ∈ c.l.safe) (v) :
    c.S.meter.act g (c.target v) = c.target v := by
  rw [target, Meter.act, gateAct_dil]
  exact congrArg (dil _) (c.act_marker h v)

variable [PriceTheory]

lemma near_price :
    dist (shift c.dose.price c.cash) (c.S.price c.target) ≤ scale c.q / u.P := by
  have h := c.S.dist_price_le d.arena.unram (fun v => shift (c.dose.Q v) c.cash) c.target
  rw [c.S.price_shift d.arena.unram, ← Finset.sum_mul, VPlace.sum_weight, one_mul] at h
  refine h.trans ((Finset.sum_le_sum (fun v _ =>
    mul_le_mul_of_nonneg_left (c.near v) (VPlace.weight_pos v).le)).trans_eq ?_)
  rw [← Finset.sum_mul, VPlace.sum_weight, one_mul]

lemma fixed_price {g} (h : g ∈ c.l.safe) :
    c.S.meter.act g (c.S.price c.target) = c.S.price c.target :=
  (c.S.price_law d.arena.unram).act c.target g |>.symm.trans
    (congrArg _ (funext <| c.fixed_target h))

def White (X : c.Cut) : Prop :=
  ∀ {x : c.S.State}, c.site.Marker c.l.mark.bits x →
    (∀ g ∈ c.l.safe, c.S.meter.act g x = x) → pair (c.showFlag x) (indic X) = 0

variable {c} {X : c.Cut}

lemma Uncolored.white {I} (h : c.Uncolored I c.l.mark.bits X) : c.White X :=
  fun hx _ => h.zero hx

lemma white_unwarp {z : c.Flag} (hz : ∀ t, c.White (cut z t))
    {B : d.script.Bop} (hr : B.Rat) (hs : B.Safe c.l.safe)
    (hb : Function.Bijective (c.P.act B)) (t) :
    c.White (cut (unwarp (c.P.act B) z) t) := by
  intro x hx hi
  rw [← pair_warp (c.P.act B), c.warp_show hr hs hi, warp_indic hb, ← cut_warp hb, warp_unwarp]
  exact hz t hx hi

lemma White.zero_target (h : c.White X) (v) :
    pair (c.showFlag (c.target v)) (indic X) = 0 :=
  h (.ch (c.ch_target v)) fun _ hg => c.fixed_target hg v

lemma White.zero_price (h : c.White X) :
    pair (c.showFlag (c.S.price c.target)) (indic X) = 0 :=
  h ⟨c.target,c.ch_target,rfl⟩ fun _ hg => c.fixed_price hg

omit [PriceTheory] in
private lemma error {x y : c.S.State}
    (h : pair (c.showFlag x) (indic X) = 0)
    (d : dist (shift y c.cash) x ≤ scale c.q / u.P) :
    |pair (c.showFlag y) (indic X) + c.cash * len X| ≤
      (actSlot c.q).width * (scale c.q / u.P) := by
  have hp := abs_pair_sub_left (c.showFlag (shift y c.cash)) (c.showFlag x) (indic X)
  rw [h, sub_zero] at hp
  rw [← show len (indic X) = len X from len_ind _, ← pair_shift_left, ← c.show_shift]
  apply hp.trans
  refine le_of_sq_le_sq ?_ (mul_nonneg (actSlot _).width_pos.le (by money only))
  rw [mul_pow, c.dist_sq_show, show size (indic X) ^ 2 = len X from size_sq_ind _]
  have : len X ≤ (actSlot c.q).width := (len_le_total X).trans_eq c.vol
  calc
    _ ≤ (actSlot c.q).width * (scale c.q / u.P) ^ 2 * (actSlot c.q).width := by
      have := len_nonneg X
      have := (actSlot c.q).width_pos
      gcongr
    _ = _ := by ring

lemma White.error_charge (h : c.White X) (v) :
    |pair (c.showFlag (c.dose.Q v)) (indic X) + c.cash * len X| ≤
      (actSlot c.q).width * (scale c.q / u.P) :=
  error (h.zero_target v) (c.near v)

lemma White.error_quote (h : c.White X) :
    |pair (c.dose.quoteOn c.slot) (indic X) + c.cash * len X| ≤
      (actSlot c.q).width * (scale c.q / u.P) :=
  error h.zero_price c.near_price

end OAI.NumberTheory.ShaFiniteness.Activation.SceneV
