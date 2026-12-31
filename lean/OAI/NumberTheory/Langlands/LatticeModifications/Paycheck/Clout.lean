module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Whistle
public import OAI.NumberTheory.Langlands.LatticeModifications.Paycheck.Contest

import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Calendar.Issuing
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Window.SleeveFit

/-!
# Challengers through a clipped VP window

At each chip the challenger is a tenant for the VP panel met with
our residue award. Transfers `Dives` across narrowing. Earns VP coupons
using `slide` (or top at zero yaw).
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

open Custodian Pillar

section
variable {B : Bench} {p n : Lamp B} {h : Holder p}
structure Clear (h : Holder p) : Prop extends Sleeve h where
  good : p.Good
  sal {X} (A : h.c.Cut X) : h.sal A

namespace Clear
variable (u : Clear h)
include u
variable {X Y : B.N}

lemma range (f : Mor X Y) :
    h.showCut (h.c.ev.map f).range = (p.eval.map f).range := by
  simpa [Palet.map, u.valid.top] using u.valid.map f (u.sal ⊤)

lemma push (A : h.c.Cut X) :
    h.showCut ((tau h.width _).push A) = (p.τ.app _).push (h.showCut A) := by
  rw [u.valid.push _ (u.sal _), u.alpha]

lemma deep (X) :
    h.showCut (X := X) (tau h.width _).range = p.deep _ := by
  simpa [Lamp.deep, u.valid.top] using u.push (X := X) ⊤

lemma wrap (f : Mor X Y) (E) :
    p.wr ((p.eval.map f).range ⊔ p.deep _) E =
      (p.eval.map (f ▷ₐ E)).range ⊔ p.deep _ := by
  rw [u.good.bright.wr_sup, u.good.bright.wr_range, Active.wr_passive, ← u.good.deep_wr]

variable {S : p.Shade n}

omit u in
private lemma reduce {Z : B.N} (shade : S.Sound) {f : Mor X Y} {g : Mor Z Y}
    (le : (p.eval.map f).range ≤ (p.eval.map g).range ⊔ p.deep _) :
    (n.eval.map f).range ≤ (n.eval.map g).range := by
  have rf : S.Reduces (p.eval.map f).range (n.eval.map f).range :=
    shade.reduces_range (B.F.map f)
  have rg : S.Reduces ((p.eval.map g).range ⊔ p.deep _) (n.eval.map g).range := by
    rw [← sup_bot_eq (a := (n.eval.map g).range)]
    exact (shade.reduces_range _).sup shade ((shade.matches_deep _).reduces shade)
  apply sup_eq_right.mp
  exact (rf.sup shade rg).unique shade (by rw [sup_eq_right.mpr le]; exact rg)

/-- A stoked tenant diving into award+deep dives at narrow into award. -/
lemma dive (l : p.Lit) (shade : S.Sound) (nn : Narrow n) (f : Mor X Y) {A : h.c.Cut Y}
    (le : A ≤ (h.c.ev.map f).range ⊔ (tau h.width _).range) :
    nn.lit.palet.Dives (tUnit _) (n.wr (n.eval.map f).range (tUnit _)) (stoke h A) := by
  have shown := Window.mono u.valid (u.sal _) (u.sal _) le
  rw [u.valid.sup (u.sal _) (u.sal _), u.range, u.deep] at shown
  have d := Window.dives u.valid l (u.sal _)
    (stoke_tenant _ u.toSleeve (u.sal A)).dives
  rw [u.valid.wr _ (u.sal _)] at d
  obtain ⟨D, r, e, col⟩ := d.witness
  have wide := col.trans (l.palet.wr_mono (l.palet.wr_mono shown))
  refine ⟨d.rank, D, r, e, ?_⟩
  let f' := (stoke h A).val ≫ₐ Y ◁ₐ e.hom ≫ₐ (tAssoc ..).inv
  change (p.eval.map f').push ⊤ ≤ p.wr (p.wr _ _) _ at wide
  change (n.eval.map f').push ⊤ ≤ n.wr _ _
  rw [u.wrap, u.wrap, Mor.push_top] at wide
  rw [nn.wr_range, nn.wr_range, Mor.push_top]
  exact reduce shade wide

end Clear
end

lemma price_wr {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C] (G : Palet N C)
    {X E} (one : G.rank E = 1) (A B : G.Cut X) :
    gap (G.wr A E) (G.wr B E) = gap A B := by
  rw [G.gap_wr, one, mul_one]

lemma Chip.page [PrintingKit] (h : Chip s b x c A) (live : s.F.White x) :
    PlainPage s A := by
  let s' := { s with trim := fun _ => True, starts := fun _ _ => True }
  have step : PIT.Steps s' x A :=
    ⟨h.allowed, h.plain.mono (fun _ p => ⟨p, trivial⟩), trivial, h.width⟩
  have l := PrintingKit.steps (s := s') live step
  exact ⟨l.toAllowed, l.plain, l.supports, l.slots⟩

namespace Tour
variable {t : Contest s b punch d a g r D} (w : Tour t)

lemma clear : ∀ᶠ i in s.U.f, Clear (w.h i) := by
  filter_upwards [w.sponsor.shade, w.sponsor.clear, w.sponsor.loose.sleeve]
    with i sh cl sl
  exact ⟨sl, sh.choose_spec.wide, fun {X} => cl X⟩

abbrev ann := w.q.annual
lemma ready [LooseKit] : w.q.Ready := LooseKit.ready w.sponsor.loose

lemma ledger [WageKit] [LooseKit] : w.ann.Ledger :=
  WageKit.ledger ⟨w.ready.valid, w.sponsor.loose.sound, w.clear.mono fun _ u => u.good⟩

lemma z (h : HasWidth s.U s.F A x) : w.ann.z 0 A = w.ann.ink x := by
  unfold Annual.z
  rw [(Station.attained_of_approaches h).temper_eq]
  rfl

lemma live (h : XP.Live s.F w.a' x y) : w.O.Live (w.ann.ink x) (w.fee y) :=
  w.sponsor.live h

def add := w.fee (t.c + w.δ)

def tag := w.q.panel w.add

def mark := g.panel w.h t.c ⊔ deep w.h

def cap := w.tag ⊓ w.mark

/-- Canonical chip challenger. Tenant generated at the actual cap intersection. -/
def puncher (i Y) := stoke (w.h i) (w.cap.cut i Y)

def Stronger {Y} (v z : Button M Y) :=
  ∀ᶠ i in s.U.f, ∀ nn : Narrow (w.n i), nn.lit.palet.Beats (v i) (z i)

lemma puncher_beat [LumenKit] {v : Button M A} (sp : RoleSpare s.U A)
    (k : Carries s b punch t.w t.c v) :
    w.Stronger v (fun i => w.puncher i _) := by
  filter_upwards [w.clear, w.sponsor.shade, k, w.sponsor.rated w.chip_low (k.chip sp)]
    with i u sh spark rated nn
  have dive := u.dive (w.q.lit i) sh.choose_spec nn (g.f i t.c (A i))
    (A := w.cap.cut i (A i)) inf_le_right
  exact (LumenKit.lumen nn.lit nn.good.rich nn.power.some).beats
    (rated _ spark.2.2.2.2.2.2 nn.lit) dive

set_option backward.isDefEq.respectTransparency.types false in
lemma cap_paid (h : Chip s b t.w t.c A) : (w.q.coin A).Light (w.tag.on A) (w.cap.on A) := by
  suffices z : (w.q.coin A).Light (w.tag.on A) (w.mark.on A) from
    (Cash.Light.refl _).inf_right z
  rcases t.live.nonneg.eq_or_lt with hz | pos
  · apply Cash.light_of_le
    have top : ∀ᶠ i in s.U.f, (g.panel w.h t.c).cut i (A i) = ⊤ := by
      rw [← hz]
      exact w.sponsor.zero (by rw [hz]; exact w.chip_low) (by rw [hz]; exact h)
    filter_upwards [top] with i hi
    change _ ≤ (g.panel w.h t.c).cut i (A i) ⊔ _
    rw [hi, top_sup_eq]
    exact le_top
  have k : Chip s b t.w 1 A := {h with struck := fun _ => h.struck pos}
  exact (w.sponsor.clip t.chip_mem t.live.white (.inr k)).slide w.chip_low w.chip

lemma puncher_licensed [PrintingKit] [LooseKit] (h : Chip s b t.w t.c A) {v : Button M A}
    (k : ∀ᶠ i in s.U.f, v i = w.puncher i _) :
    w.ann.License v w.O.native 0 (w.ann.ink t.w) w.add := by
  have page := h.page t.live.white
  have hw := h.hasWidth t.live
  have a := Station.attained_of_approaches hw
  have l := w.live w.chip
  rw [← w.z hw] at l ⊢
  apply w.ready.license ⟨page, by rw [a.temper_eq]; exact a⟩ l
  let F : Battery M := fun _ => tUnit _
  refine ⟨F, w.cap.withWr A F, ?_, ?_, ?_⟩
  · filter_upwards [k, w.clear] with i z u
    rw [z]
    exact stoke_tenant _ u.toSleeve (u.sal (w.cap.cut i (A i)))
  · apply (w.ready.bid page).boxPays w.ready.reliable.toSetup l.valid
    · exact .of_forall fun i => (w.h i).c.unit_rank
    exact .of_forall fun i => (w.h i).c.wr_mono (show w.cap.cut i (A i) ≤ w.tag.cut i (A i)
      from inf_le_left)
  refine Tendsto.congr' ?_ (w.cap_paid h)
  exact .of_forall fun i => congrArg (· / _) (price_wr _ (w.h i).c.unit_rank _ _).symm

open Annual

/-- Twist leaves retain yearwise spark admissibility and use puncher. -/
def permit : Permit M :=
  fun i A z => (∃ v, XP.spark s b punch t.w t.c i A v) ∧ z = w.puncher i _

lemma replace [LumenKit] {k} {v : Button M A}
    (hint : Twist s (XP.spark s b punch t.w t.c) k v) (sp : RoleSpare s.U A) :
    ∃ z, w.Stronger v z ∧ Twist s w.permit k z := by
  induction k using Nat.strong_induction_on generalizing A with
  | h k ih =>
    rcases hint.peels with ⟨rfl, e⟩ | ⟨i, j, hi, hj, rfl, B, C, x, y, d, e, f, h⟩
    · exact ⟨_, w.puncher_beat sp e, e.mono fun _ q => .atom ⟨⟨_, q⟩, rfl⟩⟩
    obtain ⟨X, sx, tx⟩ := ih i (by omega) e (sp.mono d.left)
    obtain ⟨Y, sy, ty⟩ := ih j (by omega) f (sp.mono d.right)
    refine ⟨fun l => Spigot.twine ((M.book l).mul _ _ _) (X l) (Y l), ?_, ?_⟩
    · filter_upwards [sx, sy, h] with _ bx by' eq n
      rw [eq]
      exact (bx n).twine _ (by' n)
    · filter_upwards [tx, ty, d] with _ bx by' cat using .pair cat bx by'

end Tour

lemma Target.mild (h : Target s b punch a g r D) : Mild s where
  pad := by rw [h.pad]
  lax := by
    intro A B le
    rw [h.trim]
    exact fun e => e.mono le
  union := h.joinTrim

namespace Tour
open Annual
variable {t : Contest s b punch d a g r D} (w : Tour t)

def step := t.k • w.add
def ink := t.k • w.ann.ink t.w

def Rated {Y} (z : Button M Y) :=
  w.ann.Voucher z w.O.native 0 w.ink w.step

/-- A twisting permit is enough: every sequence of bits comes with an admissible chip. -/
lemma rated [PrintingKit] [LooseKit] [WageKit]
    {z : Button M A} (hint : Twist s w.permit t.k z) (sp : RoleSpare s.U A) :
    w.Rated z := by
  have bit : Bits s w.permit A fun B _ => Chip s b t.w t.c B := by
    intro B v e
    exact {
      allowed := ⟨e.mono fun _ h => h.2.1.choose_spec.1,
        e.mono fun _ h => h.2.1.choose_spec.2.1⟩
      spare := sp.mono (e.mono fun _ h => h.1)
      plain := e.mono fun _ h => h.2.1.choose_spec.2.2.1
      width := e.mono fun _ h => h.2.1.choose_spec.2.2.2.1
      struck pos := e.mono fun _ h => h.2.1.choose_spec.2.2.2.2.1 pos
    }
  have braid : w.ann.Braided w.permit t.w 0 t.k z :=
    ⟨hint, bit.mono (fun _ _ h => ⟨h.hasWidth t.live, h.plain⟩), t.live.white.nonneg,
      fun _ _ _ _ _ => trivial⟩
  have lic := (w.ledger.twines t.target.mild braid).license w.O.native w.sponsor.loose.sound
      _ _ (fun B v e => w.puncher_licensed (bit B v e) (e.mono fun _ h => h.2.2))
  refine ⟨lic.earns, fun c hc le => ?_⟩
  obtain ⟨y, i, j, _⟩ := lic.raises c hc le
  exact ⟨y, i, j⟩

open Mirror

structure Challenge where
  z : ∀ j, Button M (t.Y j)
  R : t.Run
  runs : ∀ᶠ i in s.U.f, (R i).Runs (M.bench i).rank (fun j => z j i)
  beat j : w.Stronger (t.v j) (z j)
  voucher j : w.Rated (z j)

/-- One challenger per axis, beaten as needed and earning VP vouchers. -/
lemma challenge [LumenKit] [BoardKit] [PrintingKit] [LooseKit] [WageKit] :
    Nonempty w.Challenge := by
  have sp j : RoleSpare s.U (t.Y j) := by
    rw [← t.target.trim]
    exact (t.honors j).walk.trim
  choose z beat tw using fun j => w.replace (t.twist j) (sp j)
  have voucher j := w.rated (tw j) (sp j)
  refine ⟨z, fun i => Mixer.make (fun j => z j i), ?_, beat, voucher⟩
  filter_upwards [eventually_all.mpr (fun j => (voucher j).earns.rank)] with i v
  exact BoardKit.make_runs (w.q.lit i).palet.isRank (w.q.lit i).palet.unit_rank v

abbrev money := costCash s w.paid t.m

namespace Challenge
variable {w} (c : w.Challenge)

def E : Battery M := fun i => (c.R i).C

def op (j) : StepOp (t.Y j) c.E := fun i => (c.R i).send j

lemma play : Plays s c.op c.z := c.runs

def Paid : Prop :=
  ∀ k, Lower w.money (t.prize w.paid c.R k)
    (∑ v : Cube.Layer (d + 1) k, w.ask v)

lemma earned [BoardKit] (paid : c.Paid) : w.Earned := by
  intro k
  apply t.cut c.R _ (paid k)
  filter_upwards [t.target.narrow, w.sponsor.shade, w.sponsor.narrow, w.sponsor.drop, t.play,
    c.runs, eventually_all.mpr c.beat] with i h sh nn drop play runs beat
  exact t.check_band _ h sh.choose_spec nn (w.q.lit i) drop play runs (fun j => beat j nn)

end Challenge
end Tour
end OAI.NumberTheory.Langlands.LatticeModifications.Paycheck
