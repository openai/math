module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Certified
public import OAI.NumberTheory.Langlands.LatticeModifications.Reckoner.Year
public import OAI.NumberTheory.Langlands.LatticeModifications.Hours
public import OAI.NumberTheory.Langlands.LatticeModifications.AssayRun.Reprint
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Clutch
import OAI.NumberTheory.Langlands.LatticeModifications.TokensMS.Padded
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic
import OAI.NumberTheory.Langlands.LatticeModifications.AssayRun.Deck

/-!
# Reading ordinary sections and units of a year at a visit

Use at either visit (calendar qualifications
as in that document). In particular `Read` reports, on the same epoch trials:

* actual-side saturation tests on the plans for **all nonempty badge subsets**
  of the inventory;
* RR asymptotic in the ordinary viewed lengths; at Rank use the donor geometry with
  shifted reference, and at Act the same with reference zero;
* marker inputs for pricing, calibrated with *that same schedule*;
* Year vocabulary ready (look and key).

This concerns the *ingredients* of year recipes; not evaluating any appointment
decision or choice of width policy, etc.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.YearWire

open Filter _root_.Topology AssayRun

section Units

/- Restore references in a steady measurement. -/

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {I : Type} {y : ℕ → S.QuakeShape} {L : Loupe I} {A : Badges}

variable {p : Nat.Primes} {l : S.Scope p} {t : Terrain l y} in
/-- Conversion of terrain units into the leading units with restored references. -/
lemma unit_restore (i : I) (q : Gears) (r : S.Leg → ℝ) :
    L.rankUnit i q A (restore t.sched r) =
      t.unit q (L.letters A i) * volumes S.clock A r := by
  let θ := fun a => S.clock.shift (-r) (t.colors a)
  have m : Mounts t r θ := fun _ => (S.clock.shift_shift_neg _ _).symm
  rw [Loupe.rankUnit, Terrain.unit, m.unit_eq, m.unit, Loupe.forget_letters]

variable {B : Backdrop} [GenericKit.{0}] [VelocityKit.{0}] {o : Outpost B}
  {l : S.Scope o.p} {t : Terrain l y} {f : Supply.Face}
  {cut : ∀ i, o.Cuts S (L.letters A i)}

/-- Restored RR on the assay cut itself. -/
lemma verdict_restore (h : Verdict (o := o) L f (fun _ => t) t A cut)
    (r : S.Leg → ℝ) :
    Tendsto (fun j => rk (cut j) / L.rankUnit j B.gears A (restore t.sched r))
      L.f (𝓝 ((restore t.sched r).harvest A)) := by
  rw [harvest_restore (s := t.sched) rfl]
  apply (h.rank_limit.div_const (volumes S.clock A r)).congr
  intro j
  rw [unit_restore, div_div]

end Units

section Calendar

open Supply

variable {I : Type} {U : UFrame I} {d : Deck U}

/-- Moving between “almost all years” and “almost all designs,
almost all years in that design”, retaining the design parameter. -/
def Disintegrates (d : Deck U) : Prop :=
  ∀ G : Loupe I → I → Prop,
    (∀ᶠ i in U.f, G (design d i) i) ↔
      ∀ᶠ i in U.f, ∀ᶠ j in (design d i).f, G (design d i) j

private lemma disintegrates (h : d.Valid) : Disintegrates d := by
  intro G
  rw [d.epoch.eventually_iff]
  apply eventually_congr
  filter_upwards [h.sync, d.epoch.fixed] with i sync fixed
  apply eventually_congr
  filter_upwards [sync, fixed] with j trays hours
  have e : design d j = design d i := by unfold design; rw [hours, trays.badges]
  rw [e]

private lemma reprice {E : Script} {m : E.Record} {q : Gears}
    {L : Loupe I} {i : I} {Leg : Type} [Fintype Leg] {c : ClockData Leg}
    {s s' : Schedule c} (p : L.Market i m q s)
    (eq : ∀ x ∈ L.pool, s.ratio x = s'.ratio x) :
    L.Market i m q s' := by
  refine ⟨p.badges, p.names, p.zoom, p.faster, fun t ht hm => ?_⟩
  have h : t.markBadge ∈ L.pool := by
    rw [← p.badges]
    refine p.names.allBadges ht (Finset.mem_union_left _ ?_)
    obtain ⟨_, _, e⟩ := hm
    simp [Token.base, e]
  rw [p.priced t ht hm, eq _ h]

end Calendar

open ArithmeticIntersections Arith Supply Solo Couture Emission Reckoner

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}]
  {W : Palace S} (P : Pulp W)
  {I : Type} {U : UFrame I}
  {X : WireSys W.bg.N}

section Statement

variable (W) in
/-- Length of ordinary book page as seen by the Year eye. -/
def pageLength (z : Look W.M X) (m : (W.bg.script S X).Record)
    (A : Badges) : ℝ :=
  let lamp := (W.hall.year z).lamp
  len lamp.H.C (lamp.eye.eval (((W.hall.actor z).chart m).book.v A))

variable (d : Deck U)
  (x : Years W.bg.N.op ((W.bg.script S X).theme I))
  (z : I → Look W.M X)
  (m : ((W.bg.script S X).theme I).Records)
  (e : X.Emb P.out.sys)
  (r : S.Leg → ℝ)

/-- Authenticate yearly section recipes and positive word economics. -/
structure Read : Prop where
  years : x = W.hall.years z
  ready : W.foundry.Ready
  keyed (i : I) : W.hall.Keyed (z i)
  calendar : Disintegrates d

  annual : ∀ᶠ i in U.f,
    let L := design d i
    (m i).Sound ∧ (m i).tray = d.tray i ∧
    L.Calibrated P.face ∧ L.Market i (m i) W.bg.gears (restore P.t.sched r)
  trial : ∀ᶠ i in U.f,
    let L := design d i
    let s := restore P.t.sched r
    ∀ A ⊆ L.pool, A.Nonempty →
      -- Actual saturation tests on exactly the ordinary plans.
      Slip (o := P.out) L P.face (fun _ => P.t) P.t A
        (fun j => e ((m j).plan (L.letters A j))) ∧
      -- RR on the viewed ordinary book. Any keyed looks (hence in particular
      -- z; at Act can even choose the viewer apertures after the design).
      ∀ w : I → Look W.M X, (∀ j, W.hall.Keyed (w j)) →
        Tendsto (fun j =>
          pageLength W (w j) (m j) A /
            ((W.bg.fuel S).ribbon (L.letters A j) * L.rankUnit j W.bg.gears A s))
          L.f (𝓝 (s.harvest A))

end Statement

variable {P} {d : Deck U}

omit [VelocityKit] in
private theorem page_length
    {z : Look W.M X} {m : (W.bg.script S X).Record}
    {A : Badges} {u : Sigils}
    (e : X.Emb P.out.sys) (ready : W.foundry.Ready) (key : W.hall.Keyed z)
    (sound : m.Sound) (sub : A ⊆ m.tray.badges) (eq : A.withZoom m.tray.badgeZoom = u) :
    pageLength W z m A = (W.bg.fuel S).ribbon u * rk (e (m.plan u)) := by
  have scale : (W.hall.year z).lamp.eye.scale = 1 := z.y.a.scale z.v
  subst u
  dsimp only [pageLength]
  erw [Bench.Eye.len_eval, scale, one_mul, e.rk_app, mul_comm]
  exact TokensMS.padded ready key.key sound sub

private abbrev Slips (P : Pulp W) (d : Deck U)
    (m : ((W.bg.script S X).theme I).Records)
    (e : X.Emb P.out.sys) : Prop :=
  ∀ᶠ i in U.f,
    let L := design d i
    ∀ A ⊆ L.pool, A.Nonempty →
      Slip (o := P.out) L P.face (fun _ => P.t) P.t A
        (fun j => e ((m j).plan (L.letters A j)))

/- Given the saturation slips, the keys and the market on a deck:
recover RR on the viewed lengths, and calibrate the market in those units. -/
private lemma assemble
    (z : I → Look W.M X)
    {m : ((W.bg.script S X).theme I).Records}
    (e : X.Emb P.out.sys)
    (r : S.Leg → ℝ)
    {s : Schedule S.clock}
    (ready : W.foundry.Ready) (keyed : ∀ i, W.hall.Keyed (z i))
    (under : d.Under P.face)
    (sound : ∀ᶠ i in U.f, (m i).Sound)
    (tray : ∀ᶠ i in U.f, (m i).tray = d.tray i)
    (prices : Marketable d m W.bg.gears (fun _ => s))
    (eq : ∀ b : Badge, b.col ∈ P.face → s.ratio b = (restore P.t.sched r).ratio b)
    (slips : Slips P d m e) :
    Read P d (W.hall.years z) z m e r := by
  have cal := disintegrates under.valid
  refine ⟨rfl, ready, keyed, cal, ?_, ?_⟩
  · have diag := (cal (fun L i => L.Market i (m i) W.bg.gears s)).mpr prices
    filter_upwards [sound, tray, calibrated under, diag] with i h t c p
    refine ⟨h, t, c, reprice p (fun _ hb => ?_)⟩
    exact eq _ (c.sub (Finset.mem_image_of_mem _ hb))
  filter_upwards [slips, prices, d.epoch.eventually_iff.mp sound] with i usage market snd
  let L := design d i
  dsimp only
  intro A hA ne
  have slip := usage A hA ne
  refine ⟨slip, fun w hw => (verdict_restore slip.verdict r).congr' ?_⟩
  filter_upwards [market, snd] with j p h
  have mem : A ⊆ (m j).tray.badges := by rw [p.badges]; exact hA
  have zoom : A.withZoom (m j).tray.badgeZoom = L.letters A j :=
    congrArg (A.withZoom ·) p.zoom
  rw [page_length (P := P) e ready (hw j) h mem zoom,
    mul_div_mul_left _ _ ((W.bg.fuel S).ribbon_pos (L.letters A j)).ne']
  rfl

/-- Restored and seat ratio agree (don't read other geometry off `P.sched`). -/
lemma ratio_restore (v : P.Viable) (b : Badge) (hb : b.col ∈ P.face) :
    P.sched.ratio b = (restore P.t.sched P.offset).ratio b := by
  rw [P.sched.ratio_relative, Schedule.ratio_relative]
  congr 1
  have hr : P.t.sched.relative b.col = P.t.colors b.col := by
    change S.clock.shift (-0) (P.t.colors b.col) = _
    rw [neg_zero, S.clock.shift_zero]
  have hd := v.displacement _ hb
  rw [hr] at hd
  change _ = S.clock.shift (-P.offset) (P.t.colors b.col)
  rw [sub_eq_iff_eq_add.mp hd]
  have add (t : S.clock.Color) :
      S.clock.shift P.offset 0 + t = S.clock.shift P.offset t := by
    funext j
    simp only [ClockData.shift_apply, Pi.add_apply, Pi.zero_apply, zero_add]
    exact add_comm _ _
  rw [add, S.clock.shift_neg_shift]

variable [Reamp.{0}] [U.CI]
    (v : P.Viable) (c : P.Certified)
    (h : P.act.Warranty W.shop P.l (W.fleet P.p))
    (slot : h.tape.Slot (W.fleet P.p))
    (pay : ∀ a : Lander.Shooting h.tape U P.y, a.Booked P.face → Salary (B := W.bg) h a P.face)
    {g : Face}

include v slot pay

/- Pay the booked frame obtained via ../Solo/Pulp/Clutch, taking aperture 1. -/
omit [Reamp] in
private lemma slips
    {m : (P.script.theme I).Records} {w : I → ℝ}
    (deck : P.ActDeck g d m w) :
    Slips P d m (.id _) := by
  let hours := Author.Hours.byCI U 1 (by simp)
  let b := slot.album hours
  let snap := P.clutch b d m
  have salary := pay snap.shooting
    ((deck.focus v.toFits b).clear (slot.range _)).booked
  filter_upwards [salary.assay] with i assay
  have weather : snap.shooting.Weather P.face i P.t := by
    exact ⟨v.fits.legal.climate (.of_forall fun _ => rfl), v.fits⟩
  exact assay P.t weather

include c

/-- At an actual-deck visit. Even if then viewing at different widths. -/
theorem act_read
    {m : (P.script.theme I).Records} {w : I → ℝ}
    (deck : P.ActDeck g d m w)
    (pol : P.act.Polished)
    (width : I → ℝ) :
    Read P d ((P.film pol).years width) (P.posts width) m (.id _) 0 :=
  assemble (P.posts width) (.id _) 0 c.shop (fun _ => c.post _) deck.under
    (c.right deck) deck.ok.tray
    (marketable deck.under.valid deck.ok _ (fun _ => P.t.sched) (fun _ => rfl))
    (fun _ _ => rfl) (slips v h slot pay deck)

/-- At a rank-deck visit. Actual saturation tests via the same stationary
appointment; apply RR shifting reference. -/
theorem rank_read
    {m : (P.seat.script.theme I).Records}
    (deck : P.RankDeck g d m) :
    Read P d (P.seat.years I) (fun _ => W.hall.look P.seat.dress) m P.turn P.offset := by
  -- At realization get the slips at *these* plans after turn, by definition
  -- of `P.realize` (../Solo/Pulp/Literal).
  have act := deck.realize v (w := fun _ => 1) (.of_forall fun _ => le_rfl)
  exact assemble (fun _ => W.hall.look P.seat.dress) P.turn P.offset c.shop (fun _ => c.seat)
    deck.under (c.left deck) deck.ok.tray
    (marketable deck.under.valid deck.ok _ (fun _ => P.sched) (fun _ => v.price))
    (ratio_restore v) (slips v h slot pay act)

end OAI.NumberTheory.Langlands.LatticeModifications.YearWire
