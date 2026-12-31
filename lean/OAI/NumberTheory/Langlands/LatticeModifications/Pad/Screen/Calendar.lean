module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pad.Screen
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Port.Gas
public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Encore
public import OAI.NumberTheory.Langlands.LatticeModifications.Union.Grant
public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Sage
import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Read

/-!
# Window wages at actual visits

At a Pose for a unary visit (e.g., the actual visit in the broad wage interpretation
at Exchange), recovering wages through StampSat.

Day solvers as assumptions. In particular the method gives a very
local criterion: we can test StampSat for any candidate by cash cost on each
year's triple of glyphs.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

noncomputable section
namespace LatticeModifications.Pad.Screen

open CategoryTheory.Langlands

open ArithmeticIntersections Arith Supply KH Filter PIT
open Bursary Solo Solo.Pulp Inspector Moray Wall Filigree
open scoped _root_.Topology Ac
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
    {W : Palace S} {P : Pulp W}
    {D : Daylight S} {r : Reservoir} {c : Census}
    {I : Type} {U : UFrame I} {w : I → ℝ}
    {d : Deck U} {f : Face} {m : (P.script.theme I).Records}
    {g : Rise P.l Unit} {M : Pantry g} {K : Set S.clock.Color}
    {j : ℕ} {v : S.FanMap} {o : P.Opals}
    {q z : ℚ} {x : Qty} {A E : I → Tokens} {n : I → Marker}
    {h : P.act.Warranty W.shop P.l (W.fleet P.p)}

/-! ### Visits -/

section Visits

/-- Our pose at actual windows. -/
structure Pose (D : Daylight S) (r : Reservoir) (w : I → ℝ)
    (d : Deck U) (f : Face) (m : (P.script.theme I).Records)
    (M : Pantry g) (K : Set S.clock.Color) (j : ℕ) (v : S.FanMap) (o : P.Opals)
    (q : ℚ) (x : Qty) (z : ℚ) : Prop where
  viable : P.Viable
  deck : P.ActDeck f d m w
  clear : M.Clear (o := P.out) D r K P.t f j v o
  range : q ∈ Set.Ioo 0 (M.rate D K)
  live : XP.Live f q x z

/-- Through any appointment at a fixed aperture (here viewed with
a Pose supplying clearance at a possibly varying aperture). -/
abbrev foyer (h : P.act.Warranty W.shop P.l (W.fleet P.p))
    (d : Deck U) (f : Face) (m : (P.script.theme I).Records) (b : ℝ) :
    Union.Foyer P I :=
  ⟨h, U, d, f, m, b⟩

/-- The jobs that will earn. -/
def Jobs (d : Deck U) (j : ℕ) (a : District g) (z : ℚ)
    (A : I → Tokens) (k : Scores P (I := I)) : Prop :=
  (z = 0 → k = ⊥) ∧
  (0 < z → StampSat (o := P.out) d P.t j a z _ (fun i => k i (glyph d A i)))

namespace Pose

variable (t : Pose D r w d f m M K j v o q x z)

include t

lemma replace {e : I → ℝ} (p : ∀ᶠ i in U.f, 1 ≤ e i) : Pose D r e d f m M K j v o q x z :=
  { t with deck := { t.deck with wide := p } }

lemma brace {b : ℝ} (p : 1 ≤ b) :
    (foyer h d f m b).Brace D r K j M (fun _ : Unit => M)
      (fun _ => v) (fun _ => o) where
  viable := t.viable
  wide := p
  act := (t.replace (.of_forall fun _ => p)).deck
  gate := t.clear.toGate
  clear _ := t.clear
  disjoint := fun _ _ ne => (ne (Subsingleton.elim ..)).elim
  toll _ _ _ := le_rfl

variable [Serre.Available.{0}]

theorem renewal [W.Installed] [Reamp.{0}] [Solo.Desk W] [LoanBank]
    (port : Port W D r c) :
    (m.station U f).Adjusted ∧
    ∃ Q, Renewal (m.station U f) x (regular P h w m f o q z) Q := by
  obtain ⟨_, b⟩ := port.backing t.viable t.range t.deck t.clear
  exact ⟨b.aboard.toAdjusted, LoanBank.renew b.aboard
    ((b.lit.stretch _ _ t.live _ t.live.white le_rfl).2 false)⟩

end Pose

lemma of_rank
    {m : (P.seat.script.theme I).Records} {o : P.seat.Opals}
    (ok : P.Viable)
    (deck : P.RankDeck f d m)
    (pu : P.Punch D r M K f j v o)
    (hq : q ∈ Set.Ioo 0 (M.rate D K))
    (l : XP.Live f q x z)
    (p : ∀ᶠ i in U.f, 1 ≤ w i) :
    Pose D r w d f (P.realize m) M K j v (o.visit P.turn) q x z :=
  ⟨ok, deck.realize ok p, pu, hq, l⟩

lemma of_saturated {a : District g} {A : I → Tokens}
    {k : SeatScores P (I := I)} (p : Saturated d j a z A k) :
    Jobs d j a z A (visit P k) := by
  refine ⟨fun u => ?_, p.2⟩
  rw [p.1 u]
  funext i s
  exact P.turn.app_bot

end Visits

/-! ### Earning -/

/-- How to test saturation: local cash cost on triple of glyphs. -/
abbrev charge (P : Pulp W) (o : P.Opals) (z : ℚ)
    (a b c : Sigils) (l : W.bg.Cuts S P.out.sys a) :=
  rdist (W.foundry.pad b l) (W.foundry.cash a b (o z c)) /
    ((W.bg.fuel S).ribbon a * P.t.unit W.bg.gears a)

theorem Jobs.mails [Serre.Available.{0}] {b : ℝ} {a : District g}
    {k : Scores P (I := I)} (job : Jobs d j a z A k) :
    (foyer h d f m b).Mails j (fun _ : Unit => a) z A (fun _ => k) :=
  ⟨fun e _ => job.1 e, fun p _ => job.2 p⟩

namespace Pose

variable (t : Pose D r w d f m M K j v o q x z)
include t

variable {b : ℝ}

lemma setup (p : 1 ≤ b) : (stage (foyer h d f m b) j).SetUp :=
  (Inspector.play (t.brace p)).held t.clear.toCove

variable [Serre.Available.{0}] (sa : Sage W D r c) (echo : EchoAPI D c h)
    (fr : Frame (m.station U f) x A E n)

include sa in
theorem opal_job (pos : 0 < z) (mark : OrdMark (m.station U f) x A n) :
    Jobs d j (M.district D v) z A (k := fun _ => o z) := by
  let h := (sa.port P.toDonor).warrant
  have brace := t.brace (h := h) le_rfl
  have setup := t.setup (h := h) le_rfl
  have spring := (sa.vernal _ h).spring setup (sa.campaign brace ())
    (t.clear.paid (Inspector.play brace).toBerth)
  refine ⟨fun e => (pos.ne' e).elim, fun _ => ?_⟩
  exact spring.receipts.saturated ((setup.stay.tier mark).drop (by decide))
    (t.live.larger t.range.2.le) pos

include fr echo

lemma medal (p : 1 ≤ b) : (stage (foyer h d f m b) j).Medal x A n :=
  echo.medal (t.setup p) fr.toBroad

lemma pitch (p : 1 ≤ b) : (stage (foyer h d f m b) j).Pitch A E n :=
  echo.pitch (t.setup p) fr

include sa

lemma encore (pos : 0 < z) (p : 1 ≤ b) :
    (stage (foyer h d f m b) j).Encore A E n (M.district D v) (M.rate D K) z
      (fun _ => o z) :=
  let brace := t.brace (h := h) p
  echo.encore (t.setup p) (sa.campaign brace ())
    (t.clear.paid (Inspector.play brace).toBerth) fr t.range t.live pos

theorem exists_jobs : ∃ k, Jobs d j (M.district D v) z A k := by
  rcases t.live.nonneg.eq_or_lt with e | pos
  · exact ⟨⊥, fun _ => rfl, fun p => (p.ne e).elim⟩
  obtain ⟨k, hk⟩ := (t.encore sa echo fr pos le_rfl).exists_sated
  exact ⟨k, fun e => (pos.ne' e).elim, fun _ => hk⟩

theorem local_test (pos : 0 < z) (k : Scores P (I := I)) :
    Jobs d j (M.district D v) z A k ↔
    Tendsto (fun i => charge P o z (glyph d A i) (glyph d E i)
      (glyph d (duo A E) i) (k i (glyph d A i))) U.f (𝓝 0) := by
  let T := stage (foyer h d f m 1) j
  have eq : Jobs d j (M.district D v) z A k ↔ T.Sated (M.district D v) z A k :=
    ⟨fun h => h.2 pos, fun h => ⟨fun e => (pos.ne' e).elim, fun _ => h⟩⟩
  refine eq.trans (((t.encore sa echo fr pos le_rfl).tuned k).symm.trans ?_)
  apply tendsto_congr'
  filter_upwards [(t.medal echo fr le_rfl).unit] with i hi
  exact congrArg (_ / ·) hi

omit sa echo

variable (cw : Union.Clockwork W D r c)
include cw

theorem story (p : 1 ≤ b) :
    (foyer h d f m b).Story D r c j (fun _ : Unit => M.district D v) z x A n :=
  (cw.tick (t.brace p) t.range.1 t.range.2 (fun _ => t.range.2) t.live fr).1

theorem pins_renewal
    {k : Scores P (I := I)} (job : Jobs d j (M.district D v) z A k)
    {Q : Plate (lamps P h w m)}
    (renewal : Renewal (m.station U f) x (regular P h w m f o q z) Q) :
    Pins P h w m U f A n k (fun i => Q.cut i (A i)) := by
  have u := cw.play (t.brace (h := h) le_rfl) t.range.1 t.range.2 (fun _ => t.range.2)
    t.live fr (fun _ => k) job.mails w Q t.deck.wide
  rw [Finset.sup_const Finset.univ_nonempty, Finset.sup_const Finset.univ_nonempty] at u
  exact u renewal

end Pose

/-! ### Pinning gives decipherment at actual windows -/

open LatticeModifications.Place Arith.Place Low

theorem Pins.deciphers {k : Scores P (I := I)}
    {b : Candidates P h w m A}
    (p : Pins P h w m U f A n k b) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ i in U.f,
      Deciphers h (w i) (word (m i) (A i)) (genRed _ (k i _))
        ((bill P h w m A i).pull (b i)) ((m.station U f).unit n i) ε := by
  filter_upwards [p.eventually (ge_mem_nhds pos)] with i hi
  exact Deciphers.certify h (k i _) hi (by simpa using pos.le)

end LatticeModifications.Pad.Screen
end
end OAI.NumberTheory.Langlands
