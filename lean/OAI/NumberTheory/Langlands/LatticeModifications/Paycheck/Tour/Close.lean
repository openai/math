module

public import OAI.NumberTheory.Langlands.LatticeModifications.Paycheck.Clout
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Holders.Display

import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Holders.WarmReflect

/-!
# VP wages at contest vertices

The `f` family is the mid-high VP panel, `low` the corresponding
mid-low, `top` the even higher VP panel. `hope` and `floor` are
the KH cuts at fine price; `paidBase` the KH cut at target yaw.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Paycheck

open Filter PIT Supply
open scoped Ac Topology

variable {I : Type} {M : Machine I} {s : Station I} {b d : ℕ}
  {p : Lamps M} {punch : XP.Brand M} {a : ℚ}
  {g : Award M} {r : Qty → ℚ → ℝ} {D : Duplex p ℚ}
  {w x : Qty} {c y : ℚ} {A : I → Tokens} {m : I → Marker}

/-! ## VP wages at contest vertices -/

section

open Custodian Pillar
open Cube hiding gap

namespace Tour
variable {t : Contest s b punch d a g r D} (w : Tour t)

abbrev Spot (v : Vtx (d + 1)) := ∀ i, (w.paid i).Cut (t.G i v)

def vp (v) (y : ℚ) : w.Spot v := w.ann.shelf 0 (t.word v) (w.fee y)

def kh (v) (y : ℚ) : w.Spot v :=
  fun i => (g.plate w.paid y).cut i (t.word v i)

def high v := w.middle v + w.δ
def f v := w.vp v (w.middle v)
def low (v) : w.Spot v :=
  w.ann.shelf 0 (t.word v) (Pillar.addC (w.fee (w.middle v)) w.q.W)
def top v := w.vp v (w.high v)
def hope v := w.kh v (w.high v)
def floor (v) : w.Spot v := fun i => (w.paid i).deep _
def paidBase v := w.kh v (t.yaw v) ⊔ w.floor v

def dusk (v) : w.Spot v :=
  fun i => ((w.paid i).τ.app _).push (w.f v i)

lemma z_word v : w.ann.z 0 (t.word v) = w.ann.ink (t.width v) :=
  w.z (t.target.walk (t.mark v)).width

lemma post v : w.ann.Post 0 (t.word v) t.m :=
  ⟨⟨trivial, by rw [w.z_word]; exact (w.live (w.mid v)).wide⟩, _, t.mark v⟩

lemma later {v z j} (e : Step v z j) :
    Annual.Later s (t.word v) (t.Y j) (t.word z) t.m :=
  ⟨t.fit_more e, .of_forall (t.more e)⟩

lemma repriced {U : UFrame I} {c k : Cash U} {r : ℝ}
    (units : ∀ᶠ i in U.f, c.unit i = k.unit i * r)
    {x} (h : c.pays x 0) : k.pays x 0 := by
  have p := Tendsto.mul_const r h
  rw [zero_mul] at p
  refine p.congr' ?_
  filter_upwards [units, c.pos, k.pos] with i u pc pk
  field_simp
  rw [u]
  ring

section

lemma payable {x} (h : (w.ann.cash t.m).pays x 0) : w.money.pays x 0 :=
  repriced (.of_forall fun _ => rfl) h

lemma fade {v} {P Q : Plate w.paid} (h : w.ann.Goes (t.word v) t.m P Q) :
    w.money.Light (fun i => P.cut i (t.word v i)) (fun i => Q.cut i (t.word v i)) := by
  apply w.payable
  simp_rw [← lag_gap]
  exact h

variable [LooseKit]

lemma stock v : w.ann.Stocked 0 (t.word v) t.m :=
  w.ready.valid.stock _ _ _ (w.post v)

lemma anti {v y z} (a : XP.Live s.F w.a' (t.width v) y) (b : XP.Live s.F w.a' (t.width v) z)
    (le : y ≤ z) : w.money.Light (w.vp v z) (w.vp v y) := by
  have tick {y} (h : XP.Live s.F w.a' (t.width v) y) :=
    (w.live h).valid.tick w.sponsor.loose.sound (w.post v).ok.2
  exact w.fade (P := w.ann.plate 0 (w.fee z)) (Q := w.ann.plate 0 (w.fee y))
    ((w.stock v).shelf.anti _ _ (tick a) (tick b) (w.sponsor.mono le))

lemma top_f v : w.money.Light (w.top v) (w.f v) :=
  w.anti (w.mid v) (w.fine v) (le_add_of_nonneg_right w.pos.le)

lemma dusk_low v : w.money.Light (w.dusk v) (w.low v) :=
  (w.fade ((w.stock v).kill _ (w.live (w.mid v)).valid) : _)

lemma low_floor v : w.money.Light (w.low v) (w.floor v) := by
  have l : w.money.Light (w.low v) (w.dusk v) :=
    (w.fade (w.ready.whole.low (w.post v) _ (w.live (w.mid v)).valid) : _)
  exact l.trans (Cash.light_of_le (.of_forall fun i => Mor.push_le_range ..))

end

def net : Annual.Net w.O.native (d + 1) :=
  w.O.native.full ⊤ ⊤ _ w.ann.W (w.ann.ink t.x) (w.fee (t.y + w.δ)) ⟨w.ink, w.step⟩

lemma rate v : w.net.a v = w.fee (w.middle v) := by
  unfold middle drift
  rw [map_add, map_nsmul, map_nsmul]
  rfl

lemma site v : w.net.z v = w.ann.z 0 (t.word v) := by
  rw [w.z_word]
  change w.q.paint (s.here t.x) + level v • t.k • w.q.paint (s.here t.w) =
    w.q.paint (s.here (t.x + level v • t.k • t.w))
  rw [map_add, map_nsmul, map_nsmul, map_add, map_nsmul, map_nsmul]

lemma pairable [LooseKit] : w.net.Pairable := by
  have l : XP.Live s.F w.a' t.x (t.y + w.δ) := by
    simpa [middle, drift, level, Contest.width] using w.mid (fun _ => false)
  have add (k : ℕ) (p : 0 < k) : w.O.Live (k • w.ann.ink t.w) (k • w.add) := by
    cases k with
    | zero => omega
    | succ k =>
      rw [succ_nsmul', succ_nsmul']
      exact w.sponsor.mix.toGood.live_nat w.sponsor.loose.sound (w.live w.chip)
        (w.live w.chip) k
  exact w.sponsor.mix.pairable_top w.sponsor.loose.sound w.sponsor.loose.sound
    w.ready.valid.window (Nat.lt_succ_iff.mpr w.sponsor.dim) (w.live l) (add _ t.pos)

namespace Challenge
variable {w} (c : w.Challenge)

abbrev stage := t.scene w.paid c.R

def coat (S : ∀ v, w.Spot v) : c.stage.Cut :=
  fun i v => (w.paid i).wr (S v i) (c.E i)

/-- VP KS debt is negligible at middle. -/
lemma cube [LooseKit] [WageKit] (k) :
    w.money.pays (c.stage.debt (c.coat w.f) (c.coat w.low) k) 0 := by
  have hops j : w.ann.Hopped w.net 0 t.word t.m j (c.z j) :=
    ⟨_, _, rfl, c.voucher j, fun _ _ e _ => ⟨rfl, later e⟩⟩
  have v := w.ledger.cubic _ w.net w.pairable 0 t.word t.m
    (fun v _ => ⟨w.post v, w.site v⟩) c.op c.z c.play hops k (Nat.zero_le _)
  unfold Annual.high Annual.low at v
  simp only [w.rate] at v
  exact w.payable v

/-- Transporting further in price: challenger still pays VP edges. -/
lemma earns : c.stage.earns w.money (c.coat w.top) := by
  intro v z e
  let j := e.step.choose
  have earns : w.ann.Earns (c.z j) 0 w.step := (c.voucher j).earns
  have pays := earns.clears _ _ _ _ (w.post v) (w.post z) (later e.step.choose_spec)
  have live v : w.O.Valid (w.fee (w.high v)) := (w.live (w.fine v)).valid
  have rate : w.fee (w.high v) + w.step = w.fee (w.high z) := by
    unfold high middle drift step add
    rw [e.level, succ_nsmul, ← map_nsmul, ← map_add]
    congr 1
    abel
  have h := pays.carry _ (live v) (by rw [rate]; exact live _)
  rw [rate] at h
  simp_rw [Cash.Light, ← lag_gap]
  refine Tendsto.congr' ?_ (w.payable h)
  filter_upwards [c.runs] with i run
  congr 1
  exact (run.cost (G := w.ann.G i) j (w.top v i) ((M.book i).mul _ _ _) (w.top z i)).symm

end Challenge
end Tour

end

/-! ## Settlement of the VP chase -/

section

open Custodian Pillar
open Cube hiding gap

namespace Tour
variable {t : Contest s b punch d a g r D} (w : Tour t)

abbrev gear := w.h.cash s t.m

lemma coin [LooseKit] v {x} (h : (w.q.coin (t.word v)).pays x 0) : w.gear.pays x 0 := by
  refine repriced (r := w.q.W⁻¹) ?_ h
  filter_upwards [(w.ready.reliable.post (w.post v)).2.1] with i h
  change _ = s.unit t.m i * ((w.h i).width / w.q.W) *
    ((w.paid i).factor / (w.paid i).factor) at h
  rw [div_self (w.paid i).pos.ne'] at h
  erw [h, w.h.cash_unit]
  ring

abbrev Raw (v : Vtx (d + 1)) := w.h.Cuts fun i => t.G i v

lemma convert {v} {a b : w.Raw v} {A B : w.Spot v} {x}
    (ha : w.h.Shows s.U a A) (hb : w.h.Shows s.U b B)
    (pay : w.gear.pays (fun i => gap (a i) (b i)) x) :
    w.money.pays (fun i => gap (A i) (B i)) x := by
  refine Tendsto.congr' ?_ pay
  filter_upwards [ha.fullGap hb] with i e
  rw [gear, w.h.cash_unit, div_mul_eq_div_div, ← e, money, Contest.cash_unit,
    div_div_eq_mul_div, mul_comm]

set_option backward.isDefEq.respectTransparency.types false in
lemma settle [LooseKit] {v} {a b : w.Raw v} {A B : w.Spot v}
    (ha : w.h.Shows s.U a A) (hb : w.h.Shows s.U b B)
    (h : (w.q.coin (t.word v)).Light a b) :
    w.money.Light A B := w.convert ha hb (w.coin _ h)

lemma showsVP v y :
    w.h.Shows s.U ((w.q.panel (w.fee y)).on (t.word v)) (w.vp v y) :=
  w.clear.mono fun _ u => ⟨u.valid, u.sal _, rfl⟩

lemma showsKH v y :
    w.h.Shows s.U ((g.panel w.h y).on (t.word v)) (w.kh v y) :=
  w.clear.mono fun _ u => ⟨u.valid, u.sal _, u.range _⟩

lemma showsFloor v :
    w.h.Shows s.U ((deep w.h).on (t.word v)) (w.floor v) :=
  w.clear.mono fun _ u => ⟨u.valid, u.sal _, u.deep _⟩

lemma showsDusk v :
    w.h.Shows s.U
      (fun i => (tau (w.h i).width _).push
        ((w.q.panel (w.fee (w.middle v))).on (t.word v) i))
      (w.dusk v) :=
  w.clear.mono fun _ u => ⟨u.valid, u.sal _, u.push _⟩

lemma clip v : Clip w.q w.fee w.a' w.δ g (t.width v) (t.word v) :=
  w.sponsor.clip (t.width_mem v) (t.now v).white (.inl ⟨_, t.mark v⟩)

lemma price v :
    w.money.pays (fun i => gap (w.hope v i) (w.floor v i)) (w.ask v) :=
  w.convert (w.showsKH v _) (w.showsFloor v) (w.sponsor.price (w.fine v) (t.mark v))

lemma hope_top [LooseKit] v : w.money.Light (w.hope v) (w.top v) :=
  w.settle (w.showsKH v _) (w.showsVP v _) ((w.clip v).inc (w.fine v))

/-- VP panel at middle fits in the ribbon (even in the extra levels beyond the first tilt). -/
lemma f_base [LooseKit] v : w.money.Light (w.f v) (w.paidBase v) :=
  (w.anti (w.raised v) (w.mid v) (w.tilt v)).trans
   (w.settle (w.showsVP v _) ((w.showsKH v _).sup (w.showsFloor v))
     ((w.clip v).slide (w.start v) (w.raised v)))

/-- Clipping the second VP cube against the first: intersection with deep enters mid-low. -/
lemma top_floor [LooseKit] v : w.money.Light (w.top v ⊓ w.floor v) (w.low v) :=
  (w.settle ((w.showsVP v _).inf (w.showsFloor v)) (w.showsDusk v)
    ((w.clip v).floor (w.mid v) (w.fine v))).trans (w.dusk_low v)

namespace Challenge
variable {w} (c : w.Challenge)

abbrev Wears (A : ∀ v, w.Spot v) (E : c.stage.Cut) :=
  ∀ v, ∀ᶠ i in s.U.f, c.coat A i v = E i v

lemma wears (A : ∀ v, w.Spot v) : c.Wears A (c.coat A) :=
  fun _ => .of_forall fun _ => rfl

lemma wearsFloor : c.Wears w.floor (t.floor w.paid c.R) :=
  fun _ => w.clear.mono fun _ u => (u.good.deep_wr ..).symm

/-- The dressed-up base KH award is precisely the ribbon. -/
lemma wearsRibbon : c.Wears w.paidBase (t.ribbon w.paid c.R) := by
  intro v
  filter_upwards [w.clear] with i u
  change (w.paid i).wr (_ ⊔ (w.paid i).deep _) _ = _
  rw [u.good.bright.wr_sup, ← u.good.deep_wr]
  rfl

lemma wearsTrim : c.Wears (fun v => w.top v ⊓ w.floor v)
    (c.coat w.top ⊓ t.floor w.paid c.R) := by
  intro v
  filter_upwards [w.clear] with i u
  change (w.paid i).wr (_ ⊓ (w.paid i).deep _) _ = _
  rw [u.good.bright.wr_inf, ← u.good.deep_wr]
  rfl

variable {A B : ∀ v, w.Spot v} {E F : c.stage.Cut}

lemma quote {x} (ha : c.Wears A E) (hb : c.Wears B F)
    (h : ∀ v, w.money.pays (fun i => gap (A v i) (B v i)) (x v)) :
    c.stage.quote w.money E F x := by
  intro v
  refine Tendsto.congr' ?_ (h v)
  filter_upwards [ha v, hb v, c.runs] with i a b run
  rw [← a, ← b]
  congr 1
  exact (price_wr (w.ann.G i) run.one _ _).symm

lemma le (ha : c.Wears A E) (hb : c.Wears B F)
    (h : ∀ v, w.money.Light (A v) (B v)) :
    c.stage.le w.money E F :=
  c.quote (x := fun _ => 0) ha hb h

/-- The KS chase pays for the fine bound. -/
lemma paid [LooseKit] [WageKit] : c.Paid := by
  intro k
  exact Scene.chase k
    (c.quote (c.wears w.hope) c.wearsFloor w.price)
    (c.cube k)
    c.earns
    (c.le (c.wears _) (c.wears _) w.hope_top)
    (c.le (c.wears _) (c.wears _) w.top_f)
    (c.le (c.wears _) c.wearsRibbon w.f_base)
    (c.le (c.wears _) c.wearsFloor w.low_floor)
    (c.le c.wearsTrim (c.wears _) w.top_floor)

end Challenge

lemma earned [LooseKit] [WageKit] [PrintingKit] [Mirror.BoardKit] [LumenKit] :
    w.Earned :=
  let c := w.challenge.some
  c.earned c.paid

end Tour

end

end OAI.NumberTheory.Langlands.LatticeModifications.Paycheck
