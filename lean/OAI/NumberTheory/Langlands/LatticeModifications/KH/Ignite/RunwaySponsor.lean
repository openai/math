module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Ignite.RunwayScout
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Returns
public import OAI.NumberTheory.Langlands.LatticeModifications.Podium.Escort
import OAI.NumberTheory.Langlands.LatticeModifications.Podium.Endpoint
import OAI.NumberTheory.Langlands.LatticeModifications.XP.Boiler
import OAI.NumberTheory.Langlands.LatticeModifications.KH.Dues
import OAI.NumberTheory.Langlands.LatticeModifications.KH.SponsorMint
import OAI.NumberTheory.Langlands.LatticeModifications.KH.Clip.SponsorNarrow

/-!
# Sponsoring ordinary KH wages at all large widths

Ignition by twins ("neighbors"): we test at short windows using
vertical clipping with a neighbor's horizontal awards. This supplies
Paycheck sponsors on arbitrary finite sets of test width vectors.
Hence pledge at every smaller aperture; then peel.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.KH

open scoped Ac
open Filter
open scoped _root_.Topology
open Supply PIT _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place Clip
open Emission Lander Podium

namespace Ignite

lemma delta {d : ℝ} (hd : 0 < d) {ε : ℚ} (pos : 0 < ε) :
    ∃ δ : ℚ, 0 < δ ∧ δ < ε ∧ (δ : ℝ) * d ≤ 1 := by
  obtain ⟨δ, a, b⟩ := exists_rat_btwn
    (lt_min (show (0 : ℝ) < ε by exact_mod_cast pos) (div_pos one_pos hd))
  exact ⟨δ, Rat.cast_pos.mp a, Rat.cast_lt.mp (lt_min_iff.mp b).1,
    (le_div_iff₀ hd).mp (lt_min_iff.mp b).2.le⟩

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  {h : m.Warranty s l H}
  {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I}
variable {D : Daylight S} {c : Census} {v : Stay h.plate U y} {j : ℕ} {R : Province l}
  {site : Site R} {r : I → Ribbon m.outpost S} {n : ℕ} {a : ℚ}

variable {x : Qty} {A : I → Tokens} {t : I → Marker}

lemma earlier (u : OrdMark (v.test n (n+2)) x A t) : OrdMark (v.test n n) x A t := by
  refine ⟨⟨u.white, ?_, u.allowed, u.marked, ?_, u.trim⟩, u.plain⟩
  · rcases u.width with ⟨a,b,c,d⟩; exact ⟨a,b,c,d⟩
  · exact u.gate.mono fun _ b ne => le_trans (Nat.le_add_right n 2) (b ne)

private lemma earlierClaim (w : v.g.White x)
    (u : Paycheck.Claim (v.test n (n+2)) n x 1 A) :
    ∃ t, OrdMark (v.test n n) x A t := by
  rcases u with ⟨_, u⟩ | u
  · exact ⟨_, earlier u⟩
  · exact Stay.chip_ord w zero_lt_one u

private lemma free [PrintedKit] (r : I → Ribbon m.outpost S) (g : Scout v)
    (u : Paycheck.Chip (v.test n (n+2)) n x 0 A) :
    ∀ᶠ i in U.f, ((v.award r).panel g.q.h 0).cut i (A i) = ⊤ := by
  filter_upwards [v.sound,u.allowed.valid,u.plain] with i hs hv hw
  have ht : (h.treasury (r i)).Sound := Backdrop.Opals.sound _ _ _
  have hr : h.plate.actor.Ready := (h.charter.key _).shiny.toReady
  exact mint_full hr _ hs (h.capital.written _ hs) ht hv hw (g.q.h i).c.ev

variable [Serre.Available.{0}]

-- Two campaigns (actual and twin) on the same station. They use
-- the same vertical fees. Slide asserts that the actual award range
-- covers the twin range with a yaw shift, at the requested width vectors.
structure Aligned (D : Daylight S) (c : Census) (v : Stay h.plate U y)
    (j : ℕ) {R : Province l} (site : Site R) (r : I → Ribbon m.outpost S) (n : ℕ) (a : ℚ)
    (X : Finset Qty) (δ : ℚ) (twin : Site R) (r' : I → Ribbon m.outpost S) : Prop where
  e : site.e = twin.e
  salary : Salary v j site r n a
  stage : Stage D c v j twin r' n a
  slide : ∀ {d : ℝ}, 0 < d → ∀ x ∈ X, ∀ {z}, XP.Live v.g a x z → XP.Live v.g a x (z+δ) →
    OrdLE (v.test n n) x
      ((v.award r').plate (v.lamps fun _ => d) (z+δ))
      ((v.award r).plate (v.lamps fun _ => d) z)

variable [Custodian.PrintingKit] [Custodian.LooseKit]

namespace Aligned

variable {X : Finset Qty} {δ : ℚ} {twin : Site R} {r' : I → Ribbon m.outpost S}
variable (f : Aligned D c v j site r n a X δ twin r') (g : Scout v)

private lemma clip (p : 0 < δ) (d : g.d ≤ δ * twin.D)
    (hx : x ∈ X) (w : v.g.White x)
    (u : Paycheck.Claim (v.test n (n+2)) n x 1 A) :
    Paycheck.Clip (f.stage.period g (n+2)) (fee twin) a (δ+δ) (v.award r) x A := by
  obtain ⟨t, u⟩ := earlierClaim w u
  have clip : Paycheck.Clip (f.stage.period g n) (fee twin) a (δ+δ) (v.award r) x A := by
    apply (f.stage.ray g u le_rfl).paycheck p d
    · intro z live
      rw [show fee twin z = (z : ℝ) • site.e by rw [f.e]; rfl]
      exact f.salary.incidence (lit := (f.stage.ground g).lit) g.booked live u
    intro z live live'
    apply (f.stage.watches g u g.d g.booked.pos).anti
    exact (quote_tendsto (f.stage.weak g.booked.pos).narrow _ _).mp
      (f.slide g.booked.pos x hx live live' _ _ u)
  exact ⟨clip.inc, clip.slide, clip.floor⟩

include f

private lemma price {z} (live : XP.Live v.g a x z) (u : OrdMark (v.test n (n+2)) x A t) :
    (g.q.h.cash (v.test n (n+2)) t).pays
      (fun i => gap (((v.award r).panel g.q.h z).cut i (A i))
        ((Paycheck.deep g.q.h).cut i (A i))) (v.rate site x z) :=
  (f.stage.watches g (earlier u) g.d g.booked.pos).price (g := v.award r) (y := z)
    (cost_gap (f.salary.target (W := fun _ => g.d) g.booked.pos
      (.of_forall fun _ => le_rfl) le_rfl f.stage.canton.pos le_rfl) live (earlier u))

variable [PrintedKit] {W : I → ℝ} (large : ∀ᶠ i in U.f, 1 ≤ W i)
include large

private lemma sponsor (p : 0 < δ) (d : g.d ≤ δ * twin.D) (hd : g.d ≤ 1) :
    Paycheck.Sponsor (v.test n (n+2)) (v.lamps W) n ((h.narrow W r).punch v.r)
      S.clock.totalDim a (v.award r) (v.rate site) (δ+δ) X (v.lamps (fun _ => g.d))
      (f.stage.period g (n+2)) (fee twin) where
  narrow := (f.stage.weak (d := g.d) g.booked.pos).narrow
  drop := large.mono fun _ e _ _ => Scope.drop h g.booked.pos (hd.trans e)
  shade := .of_forall (f.stage.ground g).shade
  loose := f.stage.loose g _
  clear := .of_forall (fun _ _ e => Scope.clear h _ e)
  dim := f.stage.canton.holds.honest.dim.le
  mix := f.stage.canton.holds.honest.mix
  mono := f.stage.mono
  live {x z} live := by
    change R.O.Live ((R.legend y j).paint v.t v.g (v.sta.here x)) _
    rw [f.stage.canton.paint]
    exact f.stage.canton.live live
  rated {x z A} _ _ := .of_forall fun i _ mint lit =>
    mint_rated (r := h.treasury (r i)) (b := v.r i) (y := z) (A := A i)
      h.capital.staffed mint lit
  zero _ u := free r g u
  clip := f.clip g p d
  price := f.price g

end Aligned

variable [PrintedKit] [Paycheck.PaycheckKit]
variable {W : I → ℝ}

private lemma launched (peel : XP.Peeling) (large : ∀ᶠ i in U.f, 1 ≤ W i) {fare}
    (twins : ∀ (X : Finset Qty) δ, 0 < δ → ∃ (site twin : Site R), ∃ r',
      site.fare v.g v.t = fare ∧ Aligned D c v j site r n a X δ twin r') :
    Shine n (h.narrow W r) U v.g a v.r S.clock.totalDim fare := by
  obtain ⟨s, _, _, rfl, earning⟩ := twins ∅ 1 one_pos
  have funds : Paycheck.Funding (v.test n (n+2)) (v.lamps W) n ((h.narrow W r).punch v.r)
      S.clock.totalDim a (v.award r) (v.rate s) := by
    intro X ε pe
    obtain ⟨δ, p, q⟩ := exists_between (half_pos pe)
    obtain ⟨site, twin, _, eq, f⟩ := twins X δ p
    rw [show v.rate s = v.rate site by funext; unfold Stay.rate; rw [eq]]
    obtain ⟨g, d⟩ := scouting v (lt_min (mul_pos (Rat.cast_pos.mpr p) f.stage.positive) one_pos)
    exact ⟨δ+δ, add_pos p p, by linarith, _, _, _, _, _, _, _, f.sponsor g large p
      (d.trans_le (min_le_left ..)) (d.trans_le (min_le_right ..))⟩
  have nk : n < n+2 := by omega
  have perm := earning.stage.permit
  have pos := earning.stage.canton.pos
  have tariff := earning.salary.target zero_lt_one large nk.le pos le_rfl
  refine Podium.shine peel (v.age perm.warm large).lamp (fun _ => rfl) pos v.unary
    (perm.aboard v nk large) ?_ (earning.salary.fee zero_lt_one large nk.le) ?_ ?_
  · intro c p gap
    exact Paycheck.PaycheckKit.pledge p gap
      (earning.salary.target zero_lt_one large nk.le p gap.le) funds
  · intro w
    rw [show s.fare v.g v.t w = fun y => R.O.gross (v.pigment w) - v.rate s w y by
      funext; simp [Stay.rate]]
    exact continuous_const.sub (tariff.cont w)
  · intro w y z ly lz yz A t mark
    refine (tariff.anti ly lz yz A t mark).congr' ?_
    filter_upwards [tariff.alike lz mark, tariff.alike ly mark] with i hi hj
    rw [← hi, ← hj]
    rfl

theorem escorted (peel : XP.Peeling) (perm : Permit D c h) (post : Post D (c.emblem l) h) :
    Escort D (c.emblem l) h := by
  intro I U y v j R r n a fare W twins large
  apply launched (D := D) (c := c) (j := j) (R := R) peel large
  intro X δ p
  obtain ⟨_, _, _, eq, e, salary, k, slide⟩ := twins X δ p
  exact ⟨_, _, _, eq, e, salary, ⟨perm, k, post k⟩, slide⟩

namespace Stage

variable {a' : ℚ}

theorem shine (f : Stage D c v j site r n a) (peel : XP.Peeling) (large : ∀ᶠ i in U.f, 1 ≤ W i) :
    Shine n (h.narrow W r) U v.g a v.r S.clock.totalDim (site.fare v.g v.t) := by
  apply launched (D := D) (c := c) (j := j) (R := R) peel large
  intro X δ p
  refine ⟨site, site, r, rfl, rfl, f.salary, f, ?_⟩
  intro d hd x _ z live live'
  exact (f.weak hd).anti live live' (le_add_of_nonneg_right p.le)

theorem brill (large : ∀ᶠ i in U.f, 1 ≤ W i) (f : Stage D c v j site r 3 a)
    (peel : XP.Peeling) (p : 0 < a') (gap : a' < a) :
    XP.Brilliance (h.narrow W r) U v.g a' v.r S.clock.totalDim (site.fare v.g v.t) :=
  (f.shine peel large).brilliance p gap

end Stage
end Ignite
end OAI.NumberTheory.Langlands.LatticeModifications.KH
