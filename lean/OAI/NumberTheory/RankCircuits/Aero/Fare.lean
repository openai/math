module

public import OAI.NumberTheory.RankCircuits.Aero.Spin
public import OAI.NumberTheory.RankCircuits.Aero.Rise
public import OAI.NumberTheory.RankCircuits.Aero.Decode
public import OAI.NumberTheory.RankCircuits.Aero.Gratis

/-! # Bill rules for fares -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

namespace Inner
open Chip Spectrum Set Filter Topology
variable {S : Scene} {K L : Type} [Field K] [NormedField L]
  (d : Inner K L) (i : d.State S)
open Spool
variable {R α β : Type} (n : ℕ)
variable (r : d.Rep S) [Finite α] [Finite β]
  {a b c : Config S K α} {t w j : Extras S R L α}

lemma fare_tap_mono (c : Config S K α) (z p) :
    d.fare r c t ≤ d.fare r c (t + {.tap z p}) :=
  d.fare_le r fun n i => by
    rw [board_tap]
    exact play_mono (le_add_of_nonneg_right (d.stock_prong i).pos)

variable {z : Signal R L α} {u : R}

lemma fare_split_mono (c : Config S K α) (hu : u ∉ used t) (hz : u ∉ vars z) (s) :
    d.fare r c t ≤ d.fare r c (t + {.split u z s}) :=
  d.fare_le r fun n i => by
    rw [d.board_fresh i n c hu hz s]
    exact play_mono (le_add_of_nonneg_right (d.fold_nonneg i _ _))

lemma fare_sensor (c : Config S K α) {m : Sensor K α} (hm : 0 < m.size) (hu : u ∉ used t) :
    d.fare r (c + Config.sensor m) t =
      d.fare r c (t + {.split u (reading d.σ m) (fun _ => sensorSplit S hm)}) :=
  d.fare_eq r (.of_forall fun n i => by
    rw [d.board_fresh i n c hu (by simp [vars,reading,ofFun]),fold_sensor,board_sensor])

private lemma margin {x : ℕ → ℝ} {b e : ℝ} (h : AtMost x b) (he : b < e) :
    ∀ᶠ n in atTop, x n < e := by
  filter_upwards [h _ (half_pos (sub_pos.mpr he))] with _ hx
  linarith

variable (c : Config S K α) {F : Frame S} {A : ℕ → Book F.M}

lemma fare_tap {p : ℕ → Pair F.M}
    (h : ∀ᶠ n in atTop, TapGood F (A n) (p n) ∧ HasBook t n z ((A n).map F.site))
    {v} (hb : AtMost (fun n => tapBill F (A n) (p n)) v) :
    d.fare r c (t + {.tap z (fun n => (p n).map F.site)}) ≤ d.fare r c t + v := by
  refine d.fare_charge r fun e he => ?_
  filter_upwards [h, margin hb he] with n hn hbill
  filter_upwards [(d.rise_limit r F hn.1).eventually_le_const hbill] with i hi
  rw [board_tap]
  exact (play_pay ((d.board_has_book i n c hn.2).pay
    (d.rise_pay i hn.1.low _))).trans (add_le_add le_rfl (EReal.coe_le_coe hi))

lemma fare_split (hu : u ∉ used t) (hz : u ∉ vars z) {s : ℕ → Split F.M}
    (h : ∀ᶠ n in atTop, SplitGood F (A n) (s n) ∧ HasBook t n z ((A n).map F.site))
    (hb : AtMost (fun n => splitBill F (A n) (s n)) 0) :
    d.fare r c (t + {.split u z (fun n => (s n).map F.site)}) = d.fare r c t := by
  refine le_antisymm (d.fare_charge_zero r fun e he => ?_) (d.fare_split_mono r c hu hz _)
  filter_upwards [h, margin hb he] with n hn hbill
  filter_upwards [(d.rise_split_limit r F hn.1).eventually_le_const hbill] with i hi
  rw [d.board_fresh i n c hu hz]
  exact (play_pay ((d.board_has_book i n c hn.2).pay
    (d.fold_pay i _ (fits_map hn.1.fits _) hn.1.low _))).trans (add_le_add le_rfl (EReal.coe_le_coe hi))

variable [Nonempty α]

lemma fare_free_tap (hd : d.Nominal) {p : ℕ → Pair S.Site}
    (h : ∀ᶠ n in atTop, Free c t n z (p n)) :
    d.fare r c (t + {.tap z p}) = d.fare r c t := by
  refine le_antisymm (d.fare_charge_zero r fun e he => ?_) (d.fare_tap_mono r c _ _)
  filter_upwards [h] with n hn
  simp_rw [board_tap]
  exact d.gratis n hd hn r he

open Config

omit [Nonempty α] in
lemma fare_raw_le (h : ∀ i, d.raw i a ≤ d.raw i b) :
    d.fare r a t ≤ d.fare r b t :=
  d.fare_le r fun _ i => play_mono (add_le_add (plant_le_plant (h i)) le_rfl)

lemma fare_bit (f : α → Bool) (b : Band) (x s : ℝ) (hs : 0 < s) :
    d.fare r (c + record (S.core (x+s)) f) t ≤
      d.fare r (c + Config.mask b (fun i => if f i then 1 else 0) x s) t +
        ↑(2*s * Real.log ((2*b.a+b.b)/(b.a+b.b))) := by
  let m : Sensor K α := ⟨b,(fun i => if f i then 1 else 0),x,s⟩
  rw [← loss_unit]
  refine d.fare_raw_pay r t (d.leakage_tendsto (z:=m) hs.le zero_le_two le_rfl r) (fun i => ?_)
  rw [map_add,map_add,raw_record,raw_sensor,add_assoc]
  exact add_le_add le_rfl (d.decode_bit i (z:=m) hs.le f rfl)

lemma fare_mask_zero (b f x) :
    d.fare r (c + Config.mask b f x 0) t = d.fare r (c + record (S.core x) f) t := by
  let m : Sensor K α := ⟨b,f,x,0⟩
  have hm : 0 ≤ m.size := le_rfl
  have e : m.plus = x := add_zero _
  change d.fare r (c + sensor m) t = _
  rw [← e]
  apply le_antisymm
  · apply d.fare_raw_le r
    intro i
    rw [map_add,map_add,raw_sensor,raw_record]
    exact add_le_add le_rfl (d.lens_le i hm)
  · suffices d.fare r (c + record (S.core m.plus) f) t ≤ d.fare r (c + sensor m) t + d.tollLoss m by
      simpa [show d.tollLoss m = 0 from loss_zero _]
    refine d.fare_raw_pay r t (d.spill_tendsto hm r) (fun i => ?_)
    rw [map_add,map_add,raw_record,raw_sensor,add_assoc]
    exact add_le_add le_rfl (d.decode_lens i hm)
