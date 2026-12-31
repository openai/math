module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Salary
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Proceed


/-!
# Gear proceeds

Year synchronization of the peg award in a shooting with a spark proceed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.KH

open CategoryTheory.Langlands
open Supply PIT Emission Filter Lander _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place
open scoped _root_.Topology Ac

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  {h : m.Warranty s l H}
  {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I}


open Low Custodian
attribute [local instance] Podium.minusQ

open scoped WindowOp
section
omit [GenericKit] [VelocityKit]

lemma widen_range (d : Podium B) (v : Size) {X Y : d.armor.B.N} (f : Mor X Y) :
    d.widen v ((d.armor.eye v).eval.map f).range = ((d.listen v).map f).range := by
  rw [← Mor.push_top, ← Mor.push_top]
  have h := (d.A.op.widen v).app_map f (⊤)
  rw [(d.A.op.widen v).app_top] at h
  exact h

lemma watch_range (d : Podium B) (b : d.R.Back) {w : ℝ} (hw : 0 < w)
    {X Y : d.armor.B.N} (f : Mor X Y) :
    (d.gate b).Pair hw ((d.watch b w).map f).range ((d.listen w).map f).range := by
  rw [← Mor.push_top, ← Mor.push_top]
  exact (d.gate b).push f ((d.gate b).top hw X)

end

variable (h) [PrintedKit]

lemma watch_peg (v : Size) (r : B.Opals S m.outpost.sys) (c : ℚ) (w : Sigils) :
    ((m.watch h.polished.back v).map (r.peg b h.tailor c w)).range =
      (m.stamp h.polished.back h.tuned v.property w).red (r.gem c w) := by
  have range : ((m.armor.eye v).eval.map (r.peg b h.tailor c w)).range =
      m.ticket h.polished b v w (r.gem c w) :=
    r.peg_range h.official h.capital.conductive h.capital.staffed c w v
  have on : m.R.door.On v.property (genRed v (r.gem c w)) :=
    ((m.issuer h.polished).pair v.property (r.gem c w)).on
  apply ((watch_range _ _ v.property _).eq (m.pair_coin _ _ _ _ _ on)).mp
  erw [← widen_range _ v, range, Actual.widen_ticket]

omit [GenericKit] [VelocityKit] [Wires.ExtensionKit] [PrintedKit] in
private lemma sync_cast {C D : Ac.{0}} [Abel D] (T : AF C D)
    {X Y Z : C} (f : Mor X Y) (e : Y = Z) (p : Sb (T X)) :
    Sync (fun W => Sb (T W)) ((T.map (castArrow rfl e f)).push p) ((T.map f).push p) := by
  subst Z
  exact .refl

lemma award_sync (e : ℝ) {d : (B.script S m.outpost.sys).Record}
    (r : B.Opals S m.outpost.sys) (c : ℚ) {A : Tokens}
    (sound : d.Sound) (sub : A ⊆ d.tray.kit.tokens) (plain : A.Plain) :
    let g := (h.plate.win.locker e).gear
    Sync g.c.Cut
      (g.c.ev.map ((h.treasury r).award d c A)).range
      (proceed m.outpost (h.tape.spark d e) A.pay (r.gem c _)) := by
  have eq : ((h.tailor.actor s).chart d).book.v (d.tray.base A)
      = ((h.tailor.actor s).gear d).v (deg A) :=
    (congrArg _ (plain.base _)).trans ((h.capital.written _ sound).page sub plain).symm
  intro g
  erw [← plain.base d.tray, Costume.Treasury.award, AF.map_seq, Mor.range_seq]
  have range :
      (g.c.ev.map (r.peg b h.tailor c (word d A))).range =
        ((h.tape.spark d e).stamp (d.tray.base A)).red (r.gem c (word d A)) :=
    watch_peg h (Cloud.normalize e) r c _
  erw [range, Costume.bill, Dust.Chart.bill, dite_eq_left eq]
  exact sync_cast g.c.ev _ _ _



namespace Stay
variable {h}
    {v : Stay h.plate U y} {A : I → Tokens} {t : I → Marker} {i : I}
    (q : v.Charges A t i)
include q

lemma Charges.panel_sync {W e flap}
    (r : I → Ribbon m.outpost S) {c : ℚ} (hc : 0 < c)
    (tray : (v.r i).tray = ((v.shoot W e flap).back i).tray) :
    let p := v.shoot W e flap
    Sync (p.h i).c.Cut
      (((v.award r).panel p.h c).on A i)
      (proceed m.outpost (p.series i) (A i).pay (r i c _)) := by
  intro p
  apply h.tape.wrap (v.r i) (e i) tray
    (fun _ k => Sync (p.h i).c.Cut _ (proceed m.outpost k (A i).pay (r i c _)))
  let o : B.Opals S m.outpost.sys := r i
  have s := award_sync h (e i) o c q.sound q.valid q.plain
  have ne := q.inhabited
  unfold actualWord word Tray.currencyWord at ne
  rw [q.plain.base] at ne
  unfold Backdrop.Opals.gem at s
  rw [ite_eq_right (not_or.mpr ⟨hc.ne',ne.ne_empty⟩)] at s
  exact s


variable {W : ℝ} {e : I → ℝ} {flap : I → Option Tray}

lemma Charges.same
    {R : Province l} (j : ℕ) (a : R.O.Fee)
    (tray : (v.r i).tray = ((v.shoot W e flap).back i).tray)
    (r : I → Ribbon m.outpost S) {c : ℚ} (hc : 0 < c)
    {lit} {V D} (vi : v.d.epoch.inn i = V) (wd : (A i).pay = D) :
    let p := v.shoot W e flap
    let L := R.legend y j
    let w := p.period H v.g L v.t lit
    let x := Spark.wallet p.series V v.T (H.ore S) L D
    gap (((v.award r).panel p.h c).on A i) ((w.panel a).on A i) / (w.coin A).unit i =
      gap (proceed m.outpost (p.series i) D (r i c _)) (x.sticker (holders p.h) a i) /
      x.crate.cash i := by
  subst D V
  intro p L w x
  have s := q.panel_sync r hc tray
  have f : Sync (p.h i).c.Cut ((w.panel a).on A i) (x.sticker (holders p.h) a i) :=
    reseat_sync s.src.symm _
  have sync {g : Mirror.Gear} {X Y} {a b : g.c.Cut X} {c d : g.c.Cut Y}
      (s : Sync g.c.Cut a c) (f : Sync g.c.Cut b d) : gap a b = gap c d := by
    cases s
    exact congrArg (gap a) f.eq
  exact congrArg (· / (w.coin A).unit i) (sync (g := p.h.gears i) s f)

end Stay
end OAI.NumberTheory.Langlands.LatticeModifications.KH
