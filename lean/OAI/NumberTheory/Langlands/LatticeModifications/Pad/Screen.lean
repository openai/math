module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pad.XPBase
public import OAI.NumberTheory.Langlands.LatticeModifications.Account
public import OAI.NumberTheory.Langlands.CoutureCourse
public import OAI.NumberTheory.Langlands.LatticeModifications.Poster
import OAI.NumberTheory.Langlands.Porthole.TagMetric
import OAI.NumberTheory.Langlands.Obs.Metric

/-!
# Specializing wages on ordinary sections

Comparing horizontal with window readings in ordinary-word tests.
Even for aperture depending on year.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

noncomputable section

namespace LatticeModifications.Pad.Screen

open ArithmeticIntersections Arith Supply KH Filter PIT
open Bursary Solo Solo.Pulp Inspector Moray Wall Filigree
open scoped _root_.Topology Ac
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
    {W : Palace S}
    {I : Type} {U : UFrame I}
    {P : Pulp W}

/-! ### Readings among window ordinary sections -/

section
variable (P) (h : P.act.Warranty W.shop P.l (W.fleet P.p))
    (w : I → ℝ) (m : (P.script.theme I).Records)

abbrev lamps := ((P.film h.polished).years w).lamp m

abbrev Candidates (A : I → Tokens) :=
  ∀ i, (lamps P h w m i).Cut ((((P.film h.polished).years w).machine m).V i (A i))

abbrev Scores := EchoScore S I P.out.sys

abbrev bill (A : I → Tokens) (i : I) :=
  changeBill h.tailor (h.plate.views w i) W.shop (m i) (A i)

abbrev amount (A : I → Tokens) (k : Scores (I := I) P) (i : I) :=
  voucher h.tailor (h.plate.views w i) W.foundry _ (k i (word (m i) (A i)))

/-- The preimage agrees with the voucher in normalized distance. -/
def Pins (U : UFrame I) (f : Face) (A : I → Tokens) (n : I → Marker)
    (k : Scores (I := I) P) (b : Candidates P h w m A) : Prop :=
  Tendsto (fun i =>
    rdist ((bill P h w m A i).pull (b i)) (amount P h w m A k i)
    / (m.station U f).unit n i) U.f (𝓝 0)

abbrev regular (f : Face) (o : P.Opals) (q z : ℚ) : Plate (lamps P h w m) :=
  ((P.lights h.polished o w).duo f q m).hi z

variable {P h w m} {f : Face} {A : I → Tokens} {n : I → Marker}

set_option backward.isDefEq.respectTransparency.types false in
lemma pins_bot : Pins P h w m U f A n ⊥ (fun _ => ⊤) := by
  refine (tendsto_const_nhds (x := (0 : ℝ))).congr' (.of_forall fun i => ?_)
  change 0 = rdist ((bill P h w m A i).pull ⊤) (voucher _ _ _ _ ⊥) / _
  rw [Capital.voucher_bot]
  simp

lemma epic [Lander.PrintedKit] {d : Deck U} {b : I → ℝ} {x}
    (hm : P.ActDeck f d m b)
    (g : Broad (m.station U f) x A n) :
    ∀ᶠ i in U.f, (bill P h w m A i).Epic := by
  filter_upwards [hm.ok.sound hm.under.valid, g.allowed.valid, g.plain] with i sound v l
  exact (h.capital.validate _ sound v l).1

lemma Pins.iff {k : Scores P (I := I)}
    (b : Candidates P h w m A)
    (epic : ∀ᶠ i in U.f, (bill P h w m A i).Epic)
    (pin : Pins P h w m U f A n k b)
    (a : Candidates P h w m A) :
    Pins P h w m U f A n k a ↔
    EvenBle (m.station U f) (lamps P h w m) n a b := by
  have e (u v : Candidates P h w m A) :
      Tendsto (fun i => gap ((bill P h w m A i).pull (u i)) ((bill P h w m A i).pull (v i))
          / (m.station U f).unit n i) U.f (𝓝 0) ↔
      Ble (m.station U f) (lamps P h w m) n u v := by
    apply tendsto_congr'
    filter_upwards [epic] with i epi
    apply congrArg (· / _)
    erw [gap_pull_epic epi]
    exact ((h.tailor.actor W.shop).gap_cost (h.plate.views w i) _ _).symm
  exact (pinning_test _ _ (fun i => Scale.unit_pos ..) _ _ _ pin).trans
    (and_congr (e a b) (e b a))

end

/-! ### Specialization of cuts before billing -/

variable [Reamp.{0}] (P) (h : P.act.Warranty W.shop P.l (W.fleet P.p))
    (w : I → ℝ) (i : I)

abbrev climb :=
  P.seat.dress.climb h.tailor (h.plate.views w i) (W.poster P.p P.e (w i)).shine P.turn.spec

abbrev Before {sys : WireSys W.bg.N} (x : Tailor sys) (v : x.a.View) (u : Sigils) :=
  Sb ((x.a.eye v).eval (x.wire (W.foundry.coin u)))

variable {u : Sigils}

/-- Specialization on billed-source cuts, thus before quotient. -/
abbrev move (a : Before P.seat.tailor () u) :
    Before h.tailor (h.plate.views w i) u :=
  (climb P h w i).sp a

lemma move_voucher (k : W.bg.Cuts S P.seat.sys u) :
    move P h w i (voucher P.seat.tailor () W.foundry _ k) =
    voucher h.tailor (h.plate.views w i) W.foundry _ (P.turn k) :=
  (P.seat.dress.climb_special _ _ _ P.turn.spec (W.foundry.dye _ k)).trans
    (congrArg _ (P.turn.spec.op.sp_cyl _ _))

omit [VelocityKit] [Reamp] in
private lemma gap_before {sys : WireSys W.bg.N} (x : Tailor sys) (v : x.a.View)
    (u : Sigils) (a b : Before x v u) :
    gap a b = gap ((x.port v).tag a) ((x.port v).tag b) := by
  rw [(x.port v).gap_tag, show (x.port v).W = 1 from x.a.w v, div_one]

lemma move_gap (a b : Before P.seat.tailor () u) :
    gap (move P h w i a) (move P h w i b) ≤ gap a b := by
  erw [gap_before, gap_before _ _ _ a]
  exact ((climb P h w i).obs.gap_sp_le _ _).trans_eq (one_mul _)

lemma move_mono {a b : Before P.seat.tailor () u} (le : a ≤ b) :
    move P h w i a ≤ move P h w i b :=
  (climb P h w i).mono le

/-! ### Specialization on ordinary sections -/

variable (m : (P.seat.script.theme I).Records)
    (A : I → Tokens)

def specialize (x : Pad.Candidates P m A) : Candidates P h w (P.realize m) A :=
  fun j => (bill P h w (P.realize m) A j).push
    (move P h w j ((Pad.bill P m A j).pull (x j)))

structure Exact : Prop where
  rank : (Pad.bill P m A i).Epic
  aperture : (bill P h w (P.realize m) A i).Epic
  ker : move P h w i (Pad.bill P m A i).ker = (bill P h w (P.realize m) A i).ker

variable {P h w i m A}

/-- The move is exact on both bill kernels simultaneously.
Thus specialization really is moving cuts via quotient presentations. -/
lemma exact_ae [Lander.PrintedKit] [W.Equipped] [W.Installed]
    {d : Deck U} {f} {n} {x} (ok : P.Viable) (hm : P.RankDeck f d m)
    (g : Broad (m.station U f) x A n) :
    ∀ᶠ j in U.f, ∀ w, Exact P h w j m A := by
  have act := hm.realize ok (.of_forall fun _ => le_rfl)
  filter_upwards [hm.ok.sound hm.under.valid, act.ok.sound act.under.valid,
    g.allowed.valid, g.plain] with j sm sa v pl
  intro w
  obtain ⟨e, a⟩ := P.capital.validate () sm v pl
  obtain ⟨q, b⟩ := h.capital.validate (h.plate.views w j) sa v pl
  refine ⟨e, q, ?_⟩
  rw [a, b]
  exact move_voucher ..

set_option backward.isDefEq.respectTransparency.types false in
lemma Exact.pull (p : Exact P h w i m A) (x : Pad.Candidates P m A) :
    (bill P h w (P.realize m) A i).pull (specialize P h w m A x i) =
    move P h w i ((Pad.bill P m A i).pull (x i)) := by
  exact (Mor.pull_push _ _).trans (sup_eq_left.mpr
    (p.ker.ge.trans (move_mono P h w i (Mor.ker_le_pull ..))))

lemma Exact.gap (p : Exact P h w i m A) (x y : Pad.Candidates P m A) :
    gap (specialize P h w m A x i) (specialize P h w m A y i) ≤ gap (x i) (y i) := by
  refine (gap_pull_epic p.aperture ..).ge.trans (le_trans ?_ (gap_pull_epic p.rank ..).le)
  erw [p.pull x, p.pull y]
  exact move_gap ..

lemma Exact.debt (p : Exact P h w i m A)
    (x : Pad.Candidates P m A)
    (k : SeatScores P (I := I)) :
    rdist ((bill P h w (P.realize m) A i).pull (specialize P h w m A x i))
          (amount P h w (P.realize m) A (visit P k) i) ≤
    rdist ((Pad.bill P m A i).pull (x i))
          (voucher P.seat.tailor () W.foundry _ (k i (word (m i) (A i)))) := by
  have m_eq : move P h w i (voucher P.seat.tailor () W.foundry _ (k i (word (m i) (A i)))) =
      amount P h w (P.realize m) A (visit P k) i :=
    move_voucher ..
  erw [p.pull x, ← m_eq]
  exact add_le_add (move_gap ..) (move_gap ..)

variable {x : Qty} {T : I → Tokens} {f : Face} {n : I → Marker}
variable [Lander.PrintedKit] [W.Equipped] [W.Installed]

/-- Even through-billing pinning specializes at broad tests, with
any given aperture schedule. -/
lemma pins
    {d : Deck U} (ok : P.Viable) (hm : P.RankDeck f d m) {j} (s : f.slots = {j})
    (g : Frame (m.station U f) x A T n)
    {k : SeatScores P (I := I)} {b : Pad.Candidates P m A}
    (p : Pad.Pins P m U f A n k b) :
    Pins P h w (P.realize m) U f A n (visit P k) (specialize P h w m A b) := by
  have c := p.mul_const P.vol
  rw [zero_mul] at c
  refine squeeze_zero' (.of_forall fun i =>
    div_nonneg (rdist_nonneg ..) (Scale.unit_pos ..).le) ?_ c
  filter_upwards [exact_ae (h := h) ok hm g.toBroad, g.unit ok hm s] with i hi e
  rw [e, mul_comm P.vol, ← div_div, div_mul_cancel₀ _ P.vol_pos.ne']
  exact div_le_div_of_nonneg_right ((hi w).debt b k) (Scale.unit_pos ..).le

end LatticeModifications.Pad.Screen
end
end OAI.NumberTheory.Langlands
