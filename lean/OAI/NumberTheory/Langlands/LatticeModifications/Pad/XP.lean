module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pad.Screen.Calendar
public import OAI.NumberTheory.Langlands.LatticeModifications.Pad.Common
import OAI.NumberTheory.Langlands.LatticeModifications.EntryAdjust
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Ordinary
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkMore

/-!
# Recovery via point saturation

Exchange W, yaw wages at broad ordinary Era widths on the Seat.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

noncomputable section
namespace LatticeModifications.Pad

open ArithmeticIntersections Arith Supply KH Filter PIT
open Solo Solo.Pulp Inspector Bursary Moray Wall Filigree
open scoped _root_.Topology Ac
set_option autoImplicit false

variable {I : Type}

section
variable {s : PIT.Station I} {A : I → Tokens} {n : I → Marker} {x : Qty}

lemma Broad.of_ord (h : OrdMark s x A n)
    (trim : s.trim = RoleSpare s.U) (pad : s.pad = 0) :
    Broad s x A n where
  white := h.white
  current := h.width.current
  nonneg := h.width.le.mono fun _ hi => h.white.nonneg.trans hi
  tendsto := (h.width.to_approach pad).tendsto
  allowed := h.allowed
  spare := trim ▸ h.trim
  marked := h.marked
  gate := h.gate
  plain := h.plain

lemma strict {M : Machine I} {l : Lamps M} {P Q : Plate l}
    (r : Renewal s x P Q)
    (h : OrdMark s x A n)
    (trim : s.trim = RoleSpare s.U) (pad : s.pad = 0) :
    EvenBle s l n (fun i => P.cut i (A i)) (fun i => Q.cut i (A i)) := by
  simpa only [Plate.signed_ordinary] using
    r.strict (Broad.of_ord h trim pad).toGentle h.width.le _ _
      (Auth.ordinary h.plain) (Auth.ordinary h.plain)

end

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
    [Reamp.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
    {W : Palace S} {P : Pulp W}
    {U : UFrame I} {m : (P.seat.script.theme I).Records}
    {d : Deck U} {f : Face} {o : P.seat.Opals} {q : ℚ}
    {D : Daylight S} {r : Reservoir} {c : Census}
    {j : ℕ} {g : Rise P.l Unit} {M : Pantry g}
    {K : Set S.clock.Color} {v : S.FanMap}

set_option backward.isDefEq.respectTransparency.types false in
omit [VelocityKit] [Serre.Available] in
lemma pins_bot {A : I → Tokens} {n : I → Marker} :
    Pins P m U f A n ⊥ (fun _ => ⊤) := by
  refine (tendsto_const_nhds (x := (0 : ℝ))).congr' (.of_forall fun i => ?_)
  change 0 = rdist ((bill P m A i).pull ⊤) (voucher _ _ _ _ ⊥) / _
  rw [Capital.voucher_bot]
  simp

lemma WidePaid.pinned
    {p : P.Pier D r c} {a : District g} {A : I → Tokens} {n : I → Marker} {x z}
    {Q : Plate (lamps P m)}
    (paid : WidePaid p d f j a x z A n Q)
    {k} (sat : Saturated d j a z A k) :
    Pins P m U f A n k (fun i => Q.cut i (A i)) := by
  let b : Candidates P m A := fun i => Q.cut i (A i)
  apply (paid.criterion _ sat b).mpr
  have h : Ble (m.station U f) (lamps P m) n b b := by
    refine (tendsto_const_nhds (x := (0 : ℝ))).congr' (.of_forall fun i => ?_)
    dsimp only
    erw [(P.seat.tailor.actor W.shop).gap_cost () (b i) (b i)]
    simp
  exact ⟨h, h⟩

variable (p : P.Pier D r c)
    (ok : P.Viable)
    (h : P.RankDeck f d m)
    (pu : P.Punch D r M K f j v o)
    (hq : q ∈ Set.Ioo 0 (M.rate D K))

section
include ok h pu hq

omit [Reamp] in
lemma saturated_opal
    (sa : Sage W D r c)
    {x z A n} (l : XP.Live f q x z) (pos : 0 < z)
    (mark : OrdMark (m.station U f) x A n) :
    Saturated d j (M.district D v) z A (K := fun _ => o z) := by
  have t := Screen.of_rank ok h pu hq l (.of_forall fun _ => le_rfl)
  exact ⟨fun e => (pos.ne' e).elim, (t.opal_job sa pos (ord_realize mark)).2⟩

variable [W.Installed] [Solo.Desk W] [Gusts W]

lemma resources (port : Port W D r c) :
    Aboard (m.station U f) (lamps P m) ∧
    ∀ {x z}, XP.Live f q x z →
      Squeeze (m.station U f) x x (regular P m f o q z) (regular P m f o q z) := by
  obtain ⟨_, b⟩ := port.rankBacking ok hq h pu
  exact ⟨b.aboard, fun l => (b.lit.stretch _ _ l _ l.white le_rfl).2 false⟩

theorem issue_renewal [LoanBank] (port : Port W D r c) {x z} (l : XP.Live f q x z) :
    ∃ Q, Renewal (m.station U f) x (regular P m f o q z) Q :=
  let ⟨aboard, squeezes⟩ := resources ok h pu hq port
  LoanBank.renew aboard (squeezes l)

end

/-! ### Pins via Bid -/

abbrev account (P : Pulp W) (m : (P.seat.script.theme I).Records) :
    Bid.Yearbook W.shop I :=
  ⟨P.seat.sys, P.seat.tailor, fun _ => (), m⟩

section
variable (w : Wallet P U m f o q)
include w

omit [VelocityKit] [Serre.Available]

private lemma access [W.Equipped] [W.Installed] [Lander.PrintedKit]
    (aboard : Aboard (m.station U f) (lamps P m)) :
    (account P m).Access U f where
  ready := w.capital.ready
  staffed := w.capital.staffed
  sound := w.sound
  quotes := by
    let s := (W.silk_actual _ _).of_emb P.turn
    let k := (s.keyed P.seat.dress).key
    exact w.sound.mono fun _ => k.quotes
  aboard := aboard

variable {A E : I → Tokens} {n : I → Marker} {x : Qty}
    (fr : Frame (m.station U f) x A E n)

omit w in
/-- Distance to test, in cash. -/
private abbrev distance (P : Pulp W) (m : (P.seat.script.theme I).Records)
    (A E : I → Tokens) (k : SeatScores P (I := I)) (o : P.seat.Opals) (z : ℚ) (i : I) :=
  rdist ((account P m).padAt A E k i)
    ((account P m).cashAt A E (fun _ => o z) i)

include fr

private lemma distance_zero (l : XP.Live f q x 0) :
    (account P m).Tiny U f n (distance P m A E ⊥ o 0) := by
  refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
  filter_upwards [w.gem fr.strict l] with i hi
  rw [o.gem_zero] at hi
  change 0 = rdist
    (W.foundry.pad (word (m i) (E i)) (⊥ : W.bg.Cuts S P.seat.sys (word (m i) (A i))))
    (W.foundry.cash _ _ (o 0 (word (m i) (A i ∪ E i)))) / _
  rw [← hi]
  simp [Foundry.pad_bot, Foundry.cash_bot]

end

/-! ### Recovery -/

omit [Reamp] in
private lemma near_turn
    (p : P.Pier D r c) (d : Deck U) (m : (P.seat.script.theme I).Records) (f : Face) (j : ℕ)
    (A : I → Tokens) (V : SeatScores P (I := I)) :
    (P.marquis p d m f j 1).Near A (visit P V) (visit P V) := by
  unfold Theatre.Near Theatre.space
  simp

variable {x : Qty} {z : ℚ} {A E : I → Tokens} {n : I → Marker}
    (l : XP.Live f q x z)
    (sa : Sage W D r c)
    (echo : EchoAPI D c p.warrant)
include ok h pu hq l sa echo

omit ok h pu hq l sa echo in
/-- K for positive yaw. At each year only depends on that year's word
(given fixed day, seat, opal, deck, palette, limiting width, yaw). -/
abbrev dailyK (P : Pulp W) (d : Deck U) (f : Face) (x : Qty) (z : ℚ)
    (o : P.seat.Opals) (A : I → Tokens) : SeatScores P (I := I) :=
  elicit W.foundry d A (fun i => daily d f x i (A i)) (fun _ => o z)

omit [Reamp] in
lemma daily_saturated [P.seat.sys.Attained]
    (pos : 0 < z) (b : Broad (m.station U f) x A n) :
    Saturated d j (M.district D v) z A (dailyK P d f x z o A) := by
  have g : m.decks d f :=
    ⟨h.under.valid, h.under.nonempty, h.covers, h.ok.tray⟩
  have fr := b.frame_daily (Theme.Records.adjusted g) (pattern g)
  have pose := Screen.of_rank ok h pu hq l (.of_forall fun _ => le_rfl)
  have encore := pose.encore sa echo fr.realize pos le_rfl
  refine ⟨fun e => (pos.ne' e).elim, fun _ => ?_⟩
  exact encore.extract P.turn _ (near_turn p d m f j _ (fun _ => o z))

private lemma cash_tiny
    (w : Wallet P U m f o q)
    (fr : Frame (m.station U f) x A E n)
    {k} (sat : Saturated d j (M.district D v) z A k) :
    (account P m).Tiny U f n (distance P m A E k o z) := by
  rcases l.nonneg.eq_or_lt with e | pos
  · subst z
    rw [sat.1 rfl]
    exact distance_zero w fr l
  let pose := Screen.of_rank ok h pu hq l (.of_forall fun _ => le_rfl)
  let pitch := pose.pitch echo fr.realize le_rfl
  let encore := pose.encore sa echo fr.realize pos le_rfl
  have nr := near_turn p d m f j (duo A E) (fun _ => o z)
  have test := ((encore.tune P.turn k _ nr).mpr (sat.2 pos)).word pitch
  have div := test.div_const P.vol
  rw [zero_div] at div
  refine div.congr' ?_
  filter_upwards [fr.unit ok h pu.slots] with i e
  rw [div_div, mul_comm _ P.vol]
  exact congrArg (_ / ·) e.symm

variable [W.Equipped] [W.Installed] [Lander.PrintedKit] [LoanBank] [Solo.Desk W] [Gusts W]

/-- At the Capsule: recovery via point saturation. -/
theorem widePaid [P.seat.sys.Attained]
    (bid : (account P m).Available)
    (b : Broad (m.station U f) x A n)
    {Q : Plate (lamps P m)}
    (renewal : Renewal (m.station U f) x (regular P m f o q z) Q) :
    WidePaid p d f j (M.district D v) x z A n Q := by
  have ab := (resources ok h pu hq sa.port).1
  obtain ⟨E, fr⟩ := b.frame ab.toAdjusted
  have pose := Screen.of_rank ok h pu hq l (.of_forall fun _ => le_rfl)
  refine ⟨?_, ?_, ?_, fun _ => pose.medal echo fr.realize, ?_⟩
  · rcases l.nonneg.eq_or_lt with e | pos
    · exact ⟨⊥, fun _ => rfl, fun p => (p.ne e).elim⟩
    exact ⟨_, daily_saturated p ok h pu hq l sa echo pos b⟩
  · intro k sat
    have w := wallet p (sa.vernal _ _) ok h pu hq
    have cash := cash_tiny p ok h pu hq l sa echo w fr sat
    exact Pins.iff _ (epic w b)
      ((bid (access w ab) fr renewal).clears k (fun _ => o z) (w.debt fr.strict l) cash)
  · filter_upwards [fr.unit ok h pu.slots, (pose.medal echo fr.realize le_rfl).unit] with i e u
    exact e.trans (congrArg (P.vol * ·) u)
  · intro k sat pos w p
    exact (pose.encore sa echo fr.realize pos p).earns _ (sat.2 pos)

end LatticeModifications.Pad
end
end OAI.NumberTheory.Langlands
