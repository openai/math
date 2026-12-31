module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Salary
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Scope.SponsorScope
import OAI.NumberTheory.Langlands.LatticeModifications.KH.Clip.SponsorNarrow
import OAI.NumberTheory.Langlands.LatticeModifications.Dwash
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Station.Temper
import OAI.NumberTheory.Langlands.LatticeModifications.XP.Boiler

/-!
# Scouting a KH wage offer in VP periods

After we have the raw wages (Era Permit, Post), we run an auxiliary
shooting at an arbitrary short width. A weak ordinal ticket (no
batch advance) tests a whole VP period there: fees for this site occupy
their true paid Audit cuts and are clipped by the corresponding KH
wage columns (`Stage.ray` + `Clip`). The weak batch is necessary also
for testing columns on chips positively struck. Importantly **all**
sites/signals in the same province/slot on this station can be tested
on the very same cuts (same audit data).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.KH

open scoped Ac
open Filter
open scoped _root_.Topology
open Supply PIT _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place Clip
open Emission Lander

namespace Ignite

theorem atMark {I : Type} {M : Machine I} {p : Lamps M}
    {s : PIT.Station I} {h : Holders p} {σ : Type} {O : Pillar.Orchard σ}
    {P : Custodian.Period s h O} (hp : P.Loose) (pad : s.pad = 0)
    {x A m} (u : OrdMark s x A m) :
    P.z A = P.paint (s.here x) ∧ P.annual.Post 0 A m := by
  have hz : P.z A = P.paint (s.here x) :=
    congrArg P.paint (PIT.Station.variety_eq (PIT.Station.variety_near u.width) pad)
  refine ⟨hz, ⟨⟨trivial, ?_⟩, ⟨_, u⟩⟩⟩
  change O.wide (P.z A)
  rw [hz]
  exact hp.extensive u.white le_rfl

section
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {R : Province l}

def fee (s : Site R) : ℚ →+ R.O.Fee where
  toFun y := (y : ℝ) • s.e
  map_zero' := by simp
  map_add' _ _ := by simp [add_smul]

private lemma fee_moves {s : Site R} {K a} (p : s.Pays K a)
    {y z : ℚ} (h : y ≤ z) :
    fee s y ≤ fee s z ∧
    fee s z ≤ Pillar.addC (fee s y) ((z - (y : ℝ)) * s.D) := by
  have yz : (y : ℝ) ≤ z := by exact_mod_cast h
  constructor
  · intro t; exact mul_le_mul_of_nonneg_right yz (p.bounds t).1
  intro t
  change (z : ℝ) * s.e t ≤ (y : ℝ) * s.e t + _
  rw [← sub_le_iff_le_add', ← sub_mul]
  exact mul_le_mul_of_nonneg_left (p.bounds t).2 (sub_nonneg.mpr yz)

end

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  {h : m.Warranty s l H}
  {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I}

structure Scout (v : Stay h.plate U y) where
  d : ℝ
  e : I → ℝ
  f : I → Option Tray
  booked : (v.shoot d e f).Booked v.f

abbrev Scout.q {v : Stay h.plate U y} (g : Scout v) := v.shoot g.d g.e g.f

theorem scouting (v : Stay h.plate U y) {d} (pos : 0 < d) :
    ∃ g : Scout v, g.d = d :=
  let ⟨_, _, w⟩ := v.shooting pos
  ⟨⟨d, _, _, w⟩, rfl⟩

variable [Serre.Available.{0}]

structure Stage (D : Daylight S) (c : Census) (v : Stay h.plate U y)
    (j : ℕ) {R : Province l} (site : Site R) (r : I → Ribbon m.outpost S)
    (n : ℕ) (a : ℚ) : Prop where
  permit : Permit D c h
  canton : Canton D (c.emblem l) v j site r n a
  salary : Salary v j site r n a

namespace Stage

variable {D : Daylight S} {c : Census} {v : Stay h.plate U y} {j : ℕ} {R : Province l}
  {site : Site R} {r : I → Ribbon m.outpost S} {n : ℕ} {a : ℚ}
variable (f : Stage D c v j site r n a) (g : Scout v)
  {x : Qty} {A : I → Tokens} {t : I → Marker}
  (u : OrdMark (v.test n n) x A t)

include f

lemma positive : 0 < site.D :=
  let ⟨_, p, _⟩ := f.canton.pays_final
  p.pos

lemma mono : Monotone (fee site) :=
  let ⟨_, p, _⟩ := f.canton.pays_final
  fun _ _ h => (fee_moves p h).1

lemma weak {d} (pos : 0 < d) :
    let p := h.narrow (fun _ => d) r
    Paycheck.Target (v.test n n) n (p.punch v.r)
      a (v.award r) (v.rate site) (p.duo v.g a v.r) :=
  f.salary.target pos (.of_forall fun _ => le_rfl) le_rfl f.canton.pos le_rfl

lemma ground : g.q.run.Ground :=
  let ⟨_, p⟩ := f.permit.wages
  (p.wages g.booked).ground

abbrev period (k : ℕ) : Custodian.Period (v.test n k) g.q.h R.O :=
  (g.q.period H v.g (R.legend y j) v.t (f.ground g).lit).dial (v.click n k)

variable [Custodian.PrintingKit]

lemma loose (k) : (f.period g k).Loose := by
  have hold : g.q.Holds (c.emblem l) v.f (R.legend y j) := by
    refine f.canton.holds.can.mono fun i ⟨t, ht, climate, hr⟩ => ?_
    exact ⟨t, ⟨climate, ht⟩, hr⟩
  obtain ⟨_, p⟩ := f.permit.wages
  exact ((p.wages g.booked).loose v.climate v.nonempty v.sub f.canton.slots.symm hold).onDial _

variable [Custodian.LooseKit]

@[instance_reducible]
def audit (u : OrdMark (v.test n n) x A t) :
    Audit (v.test n n) g.q.h R.O :=
  Scope.audit g.q g.booked.pos g.booked.high (f.period g n) rfl
    (Custodian.LooseKit.ready (f.loose g n)) (atMark (f.loose g n) rfl u).2

theorem watches (d) (hd : 0 < d) :
    (f.audit g u).Watches d (v.lamps (fun _ => d)) :=
  Scope.watches g.q _ g.booked.deep d hd

/-- Match VP clipping with the KH yaw wage offer. -/
theorem ray {a' : ℚ} (h : a' ≤ a) :
    (f.audit g u).Ray (v.award r) (fee site) a' x site.D (site.R (v.pigment x)) := by
  obtain ⟨_, p, _⟩ := f.canton.pays_final
  have hz : (f.audit g u).q.z (f.audit g u).A = v.pigment x :=
    (atMark (f.loose g n) rfl u).1.trans (f.canton.paint x)
  refine {
    pos := p.pos
    live := fun hy => by rw [hz]; exact f.canton.live (hy.larger h)
    le := fun le => (fee_moves p le).2
    cont := p.cont.comp (continuous_const.prodMk continuous_id')
    pay := fun _ => by rw [hz]; exact p.pay _ _
    room := Scope.room g.q _ g.booked.deep _ _ _ p.pos
    inc := fun hy => f.salary.incidence (lit := (f.ground g).lit) g.booked (hy.larger h) u
    rate := ?_
    anti := ?_
  }
  · intro y d hy hd
    apply (f.watches g u d hd).rate
    exact (fee_gap_iff (f.weak (d := d) hd) (hy.larger h) u).mp
      (f.salary.fee (W := fun _ => d) hd (.of_forall fun _ => le_rfl) le_rfl (hy.larger h) u)
  · intro y z d hy hz le hd
    apply (f.watches g u d hd).anti
    exact anti_gap (f.weak hd) (hy.larger h) (hz.larger h) le u

end Stage
end Ignite
end OAI.NumberTheory.Langlands.LatticeModifications.KH
