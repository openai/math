module

public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Warranty
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Classic
import OAI.NumberTheory.Langlands.LatticeModifications.Place.Proof
import OAI.NumberTheory.Langlands.LatticeModifications.Smooth

/-!
# Actual eras of income
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Place
open Filter
open scoped _root_.Topology Ac
open Supply Lander ArithmeticShtukas
variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
variable {B : Backdrop}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {g : Foundry B S}
variable {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable [VelocityKit.{0}]

namespace Actual
variable (m : Actual B p)

variable {I : Type} {U : UFrame I} {f : Face}
  {T : I → Terrain l y} {t : Terrain l y}
  {s : g.Shop} {H : Fleet B.rates p}

abbrev Paying (T : I → Terrain l y) (U : UFrame I) (f : Face) :=
  Place.Paid _ (realStock m.outpost T) U f

abbrev Credible (U : UFrame I) (T : I → Terrain l y) (t : Terrain l y)
    (A : Badges) (z : I → Badge → ℕ) :=
  Shed.Auth B.gears (realStock m.outpost T) z A U (t.sched.harvest A)

namespace Warranty
variable {m} (h : m.Warranty s l H)

include h

variable (c : Terrain.Climate U f T t) (ft : Terrain.Fits f t)
include c ft

theorem paying : m.Paying T U f := by
  apply Funds.paid
  refine realFunds m.outpost c (fun A z r => ?_)
  have he : A.Nonempty := by
    by_contra k
    simpa [Finset.not_nonempty_iff_eq_empty.mp k, Badges.slots] using r.single
  have pay := h.income c ft r.toOn he
  exact ⟨pay.valid, pay.efficient, pay.paid r.single⟩

theorem ripe : Tender.Ripe (Tender.actual m.outpost T) U f := by
  rw [← realPurse]
  exact (h.paying c ft).ripe

variable {A : Badges} {z : I → Badge → ℕ}

theorem passes
    (r : Terrain.On U f A z)
    (b : Bid S (fun _ => m.outpost.sys) (Tender.lot A z)) :
    Tender.Pass (Tender.actual m.outpost T) U A z b ↔ m.Credible U T t A z b := by
  rw [← realPurse]
  exact (h.paying c ft).pass A z _ (realVolume m.outpost c r) b

theorem meets
    (hne : A.Nonempty) (r : Terrain.On U f A z)
    (q : I → (m.script S).Plan)
    (on : ∀ᶠ i in U.f, (q i).On (A.withZoom (z i)))
    (ok : Agenda.Checks (Tender.agendas (Tender.actual m.outpost T)) U (Tender.lot A z) q) :
    Meets _ (realStock m.outpost T) A z U (t.sched.harvest A) (fun i => q i _) := by
  rw [← realPurse] at ok
  obtain ⟨v,a,b⟩ := (h.paying c ft).meets A z hne r q on ok
  have k := tendsto_nhds_unique a (realVolume m.outpost c r)
  rwa [← k]

variable [QLinear B.N]

theorem spark_paid
    {q : I → (m.script S).Record}
    (hne : A.Nonempty) (r : Terrain.On U f A (Tape.filmZoom q))
    (hq : ∀ᶠ i in U.f, (q i).Sound ∧ A ⊆ (q i).tray.badges)
    (ok : Tape.Tested U h.plate T q A) (e : I → ℝ) :
    Spark.Paid (h.tape.series q e) U T t (H.ore S) A := by
  have meets := h.meets c ft hne r (fun i => (q i).plan)
    (hq.mono fun _ hi _ he => hi.1.on_tray _ (he.trans (Badges.withZoom_mono hi.2)))
    (Agenda.checks_of_pass (.of_forall fun _ => rfl) ok)
  rw [← h.fuel]
  constructor
  · refine meets.amount.congr (fun i => ?_)
    rw [cap, Shed.cap_unit]
    rfl
  · intro n ε he
    refine (meets.auth.hits n ε he).mono ?_
    intro i hi v hv
    specialize hi _ ⟨v,hv,rfl⟩
    rw [Shed.cap_mass] at hi
    exact hi

end Warranty
end Actual
end OAI.NumberTheory.Langlands.LatticeModifications.Place
