module

public import OAI.NumberTheory.Langlands.LatticeModifications.Reactor.Reception
public import OAI.NumberTheory.Langlands.LatticeModifications.Income
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Literal
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Upstairs
import OAI.NumberTheory.Langlands.LatticeModifications.KH.Stay
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Width
import OAI.NumberTheory.Langlands.LatticeModifications.Ordinary.Valid
import OAI.NumberTheory.Langlands.LatticeModifications.Sprint
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkMore

/-!
# Ordinary measurement comparison and positive signal

Applicable at coincident appointment geometry. Ordinary cuts over different
horizontal levels can be compared by their specializations at even a single
donor. Units: terrain-year units; no assertion of proximity in units of
sample masses.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Dais.Pitch

set_option autoImplicit false
open Supply Filter Terrain Reactor
open scoped _root_.Topology Ac

section Matching
variable {C : Ac.{0}} [Tensor C] {M R : WireSys C} {X : C}

/-- Measurement to within tolerance, allowing even a spectator interval.
Tolerance here is absolute; multiplying by spectator rank as in `Reached`. -/
def Hears (r : M.Emb R) (p : R.pred X) (tol : ℝ) : Prop :=
  ∃ D, ∃ a b : R.pred D, a ≤ b ∧ rk a < rk b ∧ ∃ c : M.pred (X ⊗ₒ D),
    rdist (r c) (R.ten.lcyl X a ⊔ R.ten.rect p b) ≤ tol * (rk b - rk a)

variable {r : M.Emb R} {p : R.pred X} {tol : ℝ}

/-- In particular, measuring the raw cut without adding spectator. -/
theorem Hears.raw (c : M.pred X) (h : rdist (r c) p ≤ tol) : Hears r p tol := by
  refine ⟨tUnit C, ⊥, ⊤, bot_le, by simp, M.ten.cyl _ c, ?_⟩
  simpa [rdist, gap, ← TensorPP.cyl_inf, WireSys.rk_cyl] using h

theorem Hears.reached (h : Hears r p tol) (e : tol ≤ (1 / 100 : ℝ) * rk p) :
    Reached r p :=
  let ⟨D, a, b, le, lt, c, hc⟩ := h
  ⟨D, a, b, le, lt, c, hc.trans (mul_le_mul_of_nonneg_right e (sub_nonneg.mpr lt.le))⟩

end Matching

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {I : Type} {U : UFrame I} {f g : Face} {d : Deck U}
  [GenericKit.{0}] [VelocityKit.{0}]

section Single
variable {B : Backdrop} {o : Outpost B} {l : S.Scope o.p}
  {y : ℕ → S.QuakeShape} {t : Terrain l y}
  {p q : I → ∀ w, o.Cuts S w}

/-- Ordinary appointment approval, just the single-slot checks at this deck. -/
def Assayed (t : Terrain l y) (d : Deck U) (p : I → ∀ w, o.Cuts S w) : Prop :=
  ∀ᶠ i in U.f, ∀ k, ∀ᶠ j in (d.epoch.inn i).f,
    ∀ w, w ⊆ (d.tray j).sigils → Ordinary.Single w →
      tender o t w k (p j w)

def Agrees (t : Terrain l y) (p q : I → ∀ w, o.Cuts S w) (ε : ℝ) (j : I) (w : Sigils) : Prop :=
  |rk (p j w) / t.unit B.gears w - t.sched.harvest w.forget| < ε ∧
  rdist (p j w) (q j w) / t.unit B.gears w < ε

private lemma agree_ticket
    (fits : Terrain.Fits f t) (income : o.Income l)
    {A : Badges} {z : I → Badge → ℕ} (on : On U f A z)
    (single : A.slots.card = 1)
    (hp : Prize o (fun _ => t) t U z A (fun i => p i _))
    (hq : Prize o (fun _ => t) t U z A (fun i => q i _))
    {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ j in U.f, Agrees t p q ε j (A.withZoom (z j)) := by
  have climate : Climate U f (fun _ => t) t := fits.legal.climate (by simp)
  have ne : A.Nonempty :=
    Finset.image_nonempty.mp (Finset.card_pos.mp (show 0 < A.slots.card by omega))
  have lower := ((income climate fits on ne).paid single).lower
  have positive : ∀ᶠ j in U.f, 0 < (cap o (fun _ => t) t z A).unit j :=
    .of_forall (cap ..).unit_pos
  filter_upwards [Metric.tendsto_nhds.mp (hp.tendsto lower positive) _ pos,
    (hp.tendsto_rdist hq lower positive).eventually (gt_mem_nhds pos)] with j e close
  rw [Real.dist_eq, prize_unit] at e
  change _ < _ at close
  rw [prize_unit] at close
  unfold Agrees
  rw [Badges.forget_withZoom]
  exact ⟨e, close⟩

theorem agree_epoch
    (fits : Terrain.Fits f t) (income : o.Income l) (under : d.Under f)
    (hp : Assayed t d p) (hq : Assayed t d q) :
    ∀ᶠ i in U.f, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ j in (d.epoch.inn i).f, ∀ w, w ⊆ (d.tray j).sigils →
        Ordinary.Single w → Agrees t p q ε j w := by
  let z (j : I) := (d.tray j).badgeZoom
  filter_upwards [hp, hq, under.valid.sigils_eventually, under.race_on]
    with i hp hq sig on ε pos
  let v := d.epoch.inn i
  let sel := (d.tray i).badges.powerset.filter fun A : Badges => A.slots.card = 1
  have all : ∀ᶠ j in v.f, ∀ A : Badges, A ∈ sel → Agrees t p q ε j (A.withZoom (z j)) := by
    refine (eventually_all_finset sel).mpr fun A a => ?_
    obtain ⟨ha, single⟩ := Finset.mem_filter.mp a
    replace ha := Finset.mem_powerset.mp ha
    have climate : Climate v f (fun _ => t) t := fits.legal.climate (by simp)
    have subon := on.2.sub ha
    have test : ∀ᶠ j in v.f,
        A.withZoom (z j) ⊆ (d.tray j).sigils ∧ Ordinary.Single (A.withZoom (z j)) := by
      filter_upwards [sig] with j e
      constructor
      · change _ ⊆ d.sigils j
        rw [e]
        exact Badges.withZoom_mono ha
      · simp [Ordinary.Single, single]
    apply agree_ticket fits income subon single _ _ pos
    · refine (pass_iff _ (climate.valid subon) _).mp fun k => ?_
      filter_upwards [hp k, test] with _ h t
      exact h _ t.1 t.2
    · refine (pass_iff _ (climate.valid subon) _).mp fun k => ?_
      filter_upwards [hq k, test] with _ h t
      exact h _ t.1 t.2
  filter_upwards [all, sig] with j h esig w hw single
  have sub : w ⊆ (d.tray i).badges.withZoom (z j) := esig ▸ hw
  have sub' := Sigils.forget_mono sub
  rw [Badges.forget_withZoom] at sub'
  rw [← Sigils.withZoom_forget sub]
  exact h _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr sub', single⟩)

/-- At coincident geometry with both plans assayed at this donor,
eventually every single-slot word in the deck has both
* rank (per terrain unit) close to harvest, and
* cuts close in rank metric (per terrain unit).

`agree_epoch` gives more, at speed limits before changing design.
-/
theorem agree
    (fits : Terrain.Fits f t) (income : o.Income l) (under : d.Under f)
    (hp : Assayed t d p) (hq : Assayed t d q)
    {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ j in U.f, ∀ w, w ⊆ (d.tray j).sigils →
      Ordinary.Single w → Agrees t p q ε j w :=
  d.epoch.eventually_iff.mpr ((agree_epoch fits income under hp hq).mono fun _ h => h _ pos)

end Single

open ArithmeticIntersections Arith Solo

/-- After specializing at the donor. -/
theorem assayed
    [HaveSun] [Wires.ExtensionKit.{0, 0}]
    {W : Palace S} {q : Pulp W} {m}
    (v : q.Viable) (h : q.RankDeck g d m) :
    Assayed (o := q.out) q.t d (fun j w => q.turn (m.plan j w)) :=
  (h.realize_ok v).checks _ (by rfl) h.under.nonempty

open KH

/-- Year word of the bag at that record. -/
abbrev onBag {S' : Theme I} (m : S'.Records) (A : I → Tokens) (i : I) : Sigils :=
  letters (m.tray i) (A i)

abbrev pitch {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    (t : Terrain l y) (f : Face) (x : PIT.Qty) : ℝ :=
  S.clock.nominal 0 (fun i : f => t.colors i) (fun i => x i)

omit [GenericKit] [VelocityKit] in
theorem pitch_pos {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {t : Terrain l y} (legal : t.Legal f) (sub : g ⊆ f)
    {x : PIT.Qty} (white : g.White x) (slots : g.slots.card = 1) :
    0 < pitch t g x := by
  refine S.clock.nominal_pos _ ?_ ?_
  · exact fun i => (legal.chamber i (sub i.property)).1.basic
  · constructor
    · intro i
      simpa using white.nonneg (i : Col)
    · intro h
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < g.slots.card by omega)
      obtain ⟨k, hk⟩ := white.positive _ hj
      have e : (j,k) ∈ g := by
        by_contra! bad
        exact hk.ne' (white.supports _ bad)
      exact hk.not_ge (by simpa using h ⟨_, e⟩)

omit [GenericKit] [VelocityKit] in
private theorem reads {S' : Theme I} {m : S'.Records}
    (v : d.Valid) (tr : ∀ᶠ i in U.f, m.tray i = d.tray i)
    {x A n} (tier : PIT.OrdMark (m.station U g) x A n) (slots : g.slots.card = 1)
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} (t : Terrain l y) :
    (∀ᶠ i in U.f, onBag m A i ⊆ (d.tray i).sigils ∧ Ordinary.Single (onBag m A i)) ∧
    Tendsto (fun i => t.sched.harvest (onBag m A i).forget) U.f (𝓝 (pitch t g x)) := by
  have al : Allowed U m.kit g A := tier.allowed
  have valid : ∀ᶠ i in U.f, A i ⊆ (d.tray i).kit.tokens := by
    filter_upwards [al.valid, tr] with i val h
    rw [← h]
    exact val
  have a : Load d g x A :=
    ⟨⟨valid, al.fits⟩, tier.plain, tier.width.to_approach rfl⟩
  have good : ∀ᶠ i in U.f, (onBag m A i).forget = (A i).pay ∧
      (A i).pay.slots = g.slots ∧ (A i).pay.face ⊆ g := by
    filter_upwards [a.receipts v, tr] with i r h
    refine ⟨?_, r.slots tier.white, r.on.face⟩
    rw [onBag, h]
    change (glyph d A i).forget = _
    rw [r.cash, Badges.forget_withZoom]
  constructor
  · filter_upwards [good, valid, tr] with i hs hv h
    constructor
    · rw [onBag, h]
      exact Badges.withZoom_mono ((v.tray_names i).base_sub hv)
    · rw [Ordinary.Single, hs.1, hs.2.1, slots]
  · let nominal := S.clock.nominal 0 (fun i : g => t.colors i)
    have c : Continuous nominal :=
      S.clock.continuous_nominal continuous_const continuous_const continuous_id
    have width : Tendsto (fun i (j : g) => ((A i).pay.width j : ℝ)) U.f
        (𝓝 (fun j : g => (x j : ℝ))) :=
      tendsto_pi_nhds.mpr fun j => (Rat.continuous_coe_real.tendsto _).comp
        (tendsto_pi_nhds.mp (a.pay_width v).tendsto j)
    refine ((c.tendsto _).comp width).congr' ?_
    filter_upwards [good] with i hs
    obtain ⟨j, sj⟩ := Finset.card_eq_one.mp slots
    rw [hs.1, Schedule.harvest_eq (hs.2.1.trans sj), Schedule.yield_eq _ _ hs.2.2]
    rfl

variable [HaveSun] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S} {q : Pulp W}

/-- Signal at an ordinary marker gauge in one slot. -/
theorem signal (v : q.Viable) {m} (rank : q.RankDeck f d m)
    (income : q.out.Income q.l) (sub : g ⊆ q.face) (slots : g.slots.card = 1)
    {x A n} (tier : PIT.OrdMark (m.station U g) x A n) :
    (∀ᶠ i in U.f, onBag m A i ⊆ (m.tray i).sigils ∧ Ordinary.Single (onBag m A i)) ∧
    0 < pitch q.t g x ∧
    Tendsto (fun i => rk (show W.bg.Cuts S q.seat.sys _ from m.plan i (onBag m A i)) /
        q.t.unit W.bg.gears (onBag m A i))
      U.f (𝓝 (pitch q.t g x)) := by
  obtain ⟨good, limit⟩ := reads rank.under.valid rank.ok.tray tier slots q.t
  refine ⟨?_, pitch_pos v.fits.legal sub tier.white slots, ?_⟩
  · filter_upwards [rank.ok.tray, good] with i t s
    rwa [t]
  rw [Metric.tendsto_nhds]
  intro ε pos
  have e := half_pos pos
  have h := assayed v rank
  filter_upwards [agree v.fits income rank.under h h e,
    Metric.tendsto_nhds.mp limit _ e, good] with i h h' s
  apply lt_of_le_of_lt (dist_triangle _ (q.t.sched.harvest (onBag m A i).forget) _)
  rw [← add_halves ε]
  refine add_lt_add ?_ h'
  rw [Real.dist_eq, ← q.turn.rk_app]
  exact (h _ s.1 s.2).1

/-- Matching at just one ordinary gauge.

Both arithmetic levels embed in some common level R. Suppose at the year word,
the user can measure the ordinary plan cut up to small relative error — i.e.,
per terrain unit (even on a spectator interval, adjusting also by the rank
of that interval; see `Hears` and `Hears.raw`).
-/
theorem frequency
    (v : q.Viable) {m} (rank : q.RankDeck f d m)
    (income : q.out.Income q.l) (sub : g ⊆ q.face) (slots : g.slots.card = 1)
    {x A n} (tier : PIT.OrdMark (m.station U g) x A n)
    {M R : WireSys W.bg.N} (r : M.Emb R) (e : q.seat.sys.Emb R)
    (hear : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in U.f,
      Hears r (e (m.plan i (onBag m A i))) (ε * q.t.unit W.bg.gears (onBag m A i))) :
    ∃ᶠ i in U.f, ∃ w, w ⊆ (m.tray i).sigils ∧ Ordinary.Single w ∧
      Reached r (e (m.plan i w)) := by
  obtain ⟨good, pos, limit⟩ := signal v rank income sub slots tier
  refine ((hear _ (div_pos pos (by norm_num : (0 : ℝ) < 200))).and_eventually
    (good.and (limit.eventually (lt_mem_nhds (half_lt_self pos))))).mono ?_
  rintro i ⟨h, ⟨hw, hs⟩, b⟩
  refine ⟨_, hw, hs, h.reached ?_⟩
  erw [e.rk_app]
  suffices ∀ a u b : ℝ, a / 2 * u < b → a / 200 * u ≤ 1 / 100 * b
    from this _ _ _ ((lt_div_iff₀ (unit_pos ..)).mp b)
  intros; linarith

end OAI.NumberTheory.Langlands.LatticeModifications.Dais.Pitch
