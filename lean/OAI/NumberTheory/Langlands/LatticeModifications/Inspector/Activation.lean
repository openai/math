module
public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Theatre.Cost
import OAI.NumberTheory.Langlands.LatticeModifications.KH.Canton
import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Plenty
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.AgeFacts
import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Gala
import OAI.NumberTheory.Langlands.LatticeModifications.Tailor.Quotes

/-!
# Echo proof

The rehearsal gathers the point provisions we can get from the
bumps and strict theory. From those we prove the saturation and
Seat transfer results; e.g.:

* `wins`: auction lifts strict saturation to some X;
* `sated`: any such lift satisfies saturation, using the transferred
  generation and upper bounds;
* `tuned`: thus lifting is equivalent to saturation;
* `encore`: these facts in combination with Seat extraction give the
  full result for an individual assay.

Finally we issue the rehearsal (using small holes at `band0`,
and in particular the pairing on point stamps at `job_pair`).
Closure separate.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Inspector

open KH Supply PIT Emission Filter _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place Filigree
open scoped _root_.Topology Ac
set_option autoImplicit false
attribute [local instance] Podium.minusQ

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  {h : m.Warranty s l H} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  (T : Theatre h U y) {W : WireSys B.N} {g : Rise l Unit}

namespace Theatre
open EchoUnits

omit [GenericKit] [VelocityKit] [Wires.ExtensionKit] [Serre.Available] in
private lemma generated (C : Dial U.f) (x : C.Sq) {α : Type} (u : α → C.Sq) :
    C.Generated x u ↔
    (∀ j, C.Below (u j) x) ∧
    ∀ ε : ℝ, 0 < ε → ∃ s : Finset α, ∀ᶠ i in U.f,
      gap (x i) (s.sup fun j => u j i) ≤ ε * C.unit i := by
  have w (s : Finset α) (i : I) (ε : ℝ) :
      gap (x i) (s.sup fun j => u j i) ≤ ε * C.unit i ↔ C.g x (s.sup u) i ≤ ε := by
    rw [Dial.g, Finset.sup_apply, div_le_iff₀ (C.pos i)]
  simp only [w]
  exact ⟨fun h => ⟨h.upper, h.dense⟩, fun h => ⟨h.1, h.2⟩⟩

variable (x : Qty) (A D : I → Tokens) (n : I → Marker)
  (a : District g) (rate z : ℚ) (o : Ribbon m.outpost S)

local notation "Well'" => Well (o := m.outpost) a
local notation "R" => duo A D
local notation "Y" => (fun i => o z (glyph T.d (duo A D) i))

abbrev EchoWax (r : Sprig g) (k : (T.tally A).Sq) :=
  WaxYears (o := m.outpost) T.d T.venue (r.fleck _ T.j) z
    (w := glyph T.d A) k

/-- Pointwise stamp facts needed along with the strict Garnish. -/
structure Rehearsal : Prop where
  band : T.EchoBand x A D n
  ci : U.CI
  garnish : Garnish T.d T.t T.f T.j a rate o
  live : XP.Live T.f rate x z
  pos : 0 < z
  wages (r) : Well' r →
    Engagement (o := m.outpost) T.d T.t T.f T.j rate z (glyph T.d A) r
  supply (r) : Well' r → ∃ k, T.EchoWax A z r k
  paired {r k v} : Well' r → T.EchoWax A z r k → T.EchoWax R z r v →
    (T.matchUp A D n).Tune k v
  fits {r k} : Well' r → T.EchoWax A z r k →
    (T.tally A).Below k (T.atGlyph A T.plan)
  rent : Continuous (Function.uncurry a.rent)
  balanced : a.Balanced (o := m.outpost) U T.venue z (w := glyph T.d R) Y

variable {T x A D n a rate z o}
namespace Rehearsal
variable (showing : T.Rehearsal x A D n a rate z o)
include showing

lemma earns : GarnishAt T.d T.t T.f T.j a rate z (glyph T.d R) o :=
  showing.garnish.earns showing.band.tier showing.live showing.pos

lemma strict (r : Sprig g) (w : Well' r) : ∃ v, T.EchoWax R z r v := by
  obtain ⟨v, hv⟩ := showing.garnish.supply r w
  exact ⟨_, hv showing.band.tier showing.live showing.pos⟩

lemma strict_upper {r v} (w : Well' r) (p : T.EchoWax R z r v) :
    (T.tally R).Below v Y :=
  showing.earns.upper r w v p

lemma strict_joins {M} {p : Coffer g M} (h : a.Cut p)
    (v : M × Lift → (T.tally R).Sq) (w : ∀ j, T.EchoWax R z (p.mint j) (v j)) :
    (T.tally R).Generated Y v :=
  (generated ..).mpr
    ⟨fun j => showing.strict_upper (showing.garnish.lit p h j) (w j),
      showing.earns.dense p h v w⟩

lemma wins : ∃ X, (T.matchUp A D n).Tune X Y := by
  obtain ⟨M, p, hp⟩ := showing.garnish.hasMint
  have lit := showing.garnish.lit p hp
  choose u wu using fun j => showing.supply _ (lit j)
  choose v wv using fun j => showing.strict _ (lit j)
  have := showing.ci
  obtain ⟨f, hf⟩ := UFrame.CI.exists_tendsto U
  exact showing.band.valid.auction
    (fun j => showing.paired (lit j) (wu j) (wv j))
    (showing.strict_joins hp v wv)
    (δ := fun i => 1 / ((f i : ℝ) + 1)) (fun i => by positivity)
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hf)

variable {X : (T.tally A).Sq}

lemma loose_upper (t : (T.matchUp A D n).Tune X Y)
    {r k} (w : Well' r) (p : T.EchoWax A z r k) :
    (T.tally A).Below k X := by
  obtain ⟨v, hv⟩ := showing.strict r w
  exact showing.band.valid.reflect (showing.paired w p hv) t (showing.strict_upper w hv)

lemma loose_joins (t : (T.matchUp A D n).Tune X Y)
    {M} {p : Coffer g M} (h : a.Cut p)
    (u : M × Lift → (T.tally A).Sq) (w : ∀ j, T.EchoWax A z (p.mint j) (u j)) :
    (T.tally A).Generated X u := by
  have lit := showing.garnish.lit p h
  choose v hv using fun j => showing.strict _ (lit j)
  exact showing.band.valid.generates
    (fun j => showing.paired (lit j) (w j) (hv j))
    (showing.strict_joins h v hv) t

local notation "Sat" =>
  StampSat (o := m.outpost) T.d T.t T.j a z (glyph T.d A)

lemma sated (t : (T.matchUp A D n).Tune X Y) : Sat X where
  upper _ := by rintro ⟨_, w, p⟩; exact showing.loose_upper t w p
  least k h := by
    obtain ⟨M, p, hp⟩ := showing.garnish.hasMint
    have lit := showing.garnish.lit p hp
    choose u wu using fun j => showing.supply _ (lit j)
    exact (showing.loose_joins t hp u wu).least
      (fun j => h (u j) ⟨_, lit j, wu j⟩)

lemma tuned : (T.matchUp A D n).Tune X Y ↔ Sat X := by
  refine ⟨showing.sated, fun k => ?_⟩
  obtain ⟨x', t⟩ := showing.wins
  exact showing.band.valid.change_left (k.unique (showing.sated t)) t

lemma loose (v : T.Scores) (g : T.Sated a z A v) :
    T.EchoEarned a z A v := by
  have t := showing.tuned.mpr g
  refine ⟨g, showing.band.reprice showing.rent t showing.balanced,
    ?_, ?_, showing.garnish.hasMint, showing.garnish.lit, ?_⟩
  · exact g.least _ (by rintro k ⟨_, w, p⟩; exact showing.fits w p)
  · intro r w
    obtain ⟨k, p⟩ := showing.supply r w
    obtain ⟨v, rfl⟩ := T.glyph_onto (W := m.outpost.sys) A k
    exact ⟨v, p⟩
  · intro M p hp u wu
    exact ((generated ..).mp (showing.loose_joins t hp (fun j => T.atGlyph A (u j)) wu)).2

lemma tune_actual (X V : T.Scores)
    (g : T.Near R V (fun _ => o z)) :
    T.InTune A D n X V ↔ T.Sated a z A X := by
  have c : (T.tally R).Close (T.atGlyph R V) Y := g
  exact ⟨fun t => showing.sated (showing.band.valid.change_right c.symm t),
    fun s => showing.band.valid.change_right c (showing.tuned.mpr s)⟩

lemma exists_sated : ∃ X, T.Sated a z A X := by
  obtain ⟨X, t⟩ := showing.wins
  obtain ⟨v, rfl⟩ := T.glyph_onto (W := m.outpost.sys) A X
  exact ⟨v, showing.sated t⟩

lemma encore : T.Encore A D n a rate z (fun _ => o z) where
  engages := showing.wages
  exists_sated := showing.exists_sated
  earns := showing.loose
  tune e X V g := (T.tune_hear A D n e X V).symm.trans (showing.tune_actual _ _ g)
  extract e V h := by
    obtain ⟨X, s⟩ := showing.exists_sated
    have t := (showing.tune_actual X _ h).mpr s
    exact (showing.tune_actual _ _ h).mp
      ((T.tune_hear A D n e _ _).mpr (T.tune_elicit A D n e t))
  stamp e v r w h := by
    obtain ⟨k, p⟩ := showing.supply r w
    obtain ⟨u, rfl⟩ := T.glyph_onto (W := m.outpost.sys) A k
    have t := T.tune_elicit A D n e (X := u) (V := v) (showing.paired w p h)
    exact ⟨t, fun k pk =>
      showing.band.valid.unique ((T.tune_hear A D n e _ _).mpr t)
        (showing.paired w pk h)⟩

end Rehearsal

variable {L : Daylight S}

omit [Serre.Available] in
private lemma job_pair
    (e : T.EchoBand x A D n)
    (β : Bump L h)
    {q : ℚ} (yaw : XP.Live T.f q x z)
    (qok : q ∈ Set.Ioo 0 rate) (zp : 0 < z)
    {r : Sprig g}
    (day : Morning L U T.venue T.f (r.fleck _ T.j) rate)
    {k} (w : T.EchoWax A z r k) :
    (T.tally A).Below k (T.atGlyph A T.plan) ∧
    ∀ {v}, T.EchoWax R z r v → (T.matchUp A D n).Tune k v := by
  let s := e.setup.stay
  let f := r.fleck T.venue T.j
  have j : StickerJob s f rate z A k :=
    ⟨e.medal.tick, e.medal.live yaw qok.1 qok.2, w⟩
  have wins := (β s).wins day zp j
  refine ⟨wins.2, fun {v} w' => ?_⟩
  have j' : StickerJob s f rate z R v :=
    ⟨e.strict.tick, e.strict.live yaw qok.1 qok.2, w'⟩
  have wins' := (β s).wins day zp j'
  exact e.fuse k v (.of_tendsto wins.1 wins'.1) wins'.2
    ((β s).fuse day zp j e.vacancy j' e.cat)

theorem EchoBand.rehearsal (e : T.EchoBand x A D n)
    {G : Legend.Patch l} {K}
    (v : Vernal L G h)
    (b : Balm m.outpost l L)
    (β : Bump L h)
    (c : Campaign a L G T.d T.venue T.F' T.f T.j K)
    (p : a.Paid T.d T.venue T.f T.j K (fun _ => o))
    {q : ℚ} (qok : q ∈ Set.Ioo 0 (a.rate K)) (yaw : XP.Live T.f q x z) (zp : 0 < z) :
    T.Rehearsal x A D n a (a.rate K) z o := by
  have pos := c.sound.pos K
  have live : XP.Live T.f (a.rate K) x z :=
    ⟨yaw.white, yaw.nonneg, yaw.le.trans
      (mul_le_mul_of_nonneg_right qok.2.le
        (Finset.sum_nonneg fun _ _ => yaw.white.nonneg _))⟩
  have year := e.medal.year yaw qok.1 qok.2
  have day {r : Sprig g} (w : Well' r) :=
    c.host.dayMorning c.sound w.1 pos (by linarith)
  refine
    { band := e
      ci := e.setup.stay.ci
      garnish := (v.spring e.setup c p).receipts
      live := live
      pos := zp
      wages := ?_
      supply := ?_
      paired := fun w k v => (job_pair e β yaw qok zp (day w) k).2 v
      fits := fun w k => (job_pair e β yaw qok zp (day w) k).1
      rent := ?_
      balanced := ?_ }
  · exact fun r w => engage c b year zp w
  · intro r w
    exact ⟨_, Sprig.ready b c year zp w.1⟩
  · obtain ⟨_, _, h⟩ := c.sound.hasVenue
    exact (h.pays c.host.belt 1).cont
  · obtain ⟨_, _, _, _, h⟩ := p.2
    exact (h e.tier live zp).1

end Theatre

variable {T} {L : Daylight S} {c : Census}

private theorem access0 [Lander.PrintedKit] (p : Permit L c h) (e : T.SetUp) :
    T.annals.Access U T.f where
  ready := h.ready
  staffed := h.capital.staffed
  sound := e.stay.sound
  quotes := e.stay.sound.mono fun _ hr => h.capital.key.quotes hr
  aboard := (e.stay.age p.plate_warm e.wide).aboard

omit [Serre.Available] in
private theorem band0 [Lander.PrintedKit]
    (β : Bump L h)
    (u : T.annals.Access U T.f) (k : T.annals.Holes) (e : T.SetUp)
    {x A D n} (fr : Pad.Frame T.sta x A D n) :
    T.EchoBand x A D n where
  stable := ⟨h.ready, h.capital.mass⟩
  frame := fr
  medal := Theatre.echo_medal β e fr.toBroad
  strict := Theatre.echo_medal_strict β e fr.strict
  hole := by
    refine EchoUnits.Low.of_zero (Tendsto.congr' ?_ (k u fr))
    filter_upwards [e.stay.word_marker (A := A), e.stay.word_marker (A := D),
      e.stay.word_marker (A := duo A D)] with i wa wd wt
    have t := congr (congr (congrArg (fun a d t =>
      b.hole a d (T.plan i t) / T.sta.unit n i) wa) wd) wt
    exact t

theorem mail_echo [Lander.PrintedKit] (p : Permit L c h)
    (v : Vernal L (c.emblem l) h) (g : Balm m.outpost l L)
    (β : Bump L h)
    (k : ∀ {I : Type} (y : Bid.Yearbook s I), y.Holes) :
    EchoAPI L c h where
  access := access0 p
  medal e := Theatre.echo_medal β e
  pitch e _ _ _ _ fr := Theatre.pitch_of_valid e (band0 β (access0 p e) (k _) e fr).valid
  encore e r z _ _ _ _ fr _ _ q yaw zp :=
    ((band0 β (access0 p e) (k _) e fr).rehearsal v g β r z q yaw zp).encore

end OAI.NumberTheory.Langlands.LatticeModifications.Inspector
