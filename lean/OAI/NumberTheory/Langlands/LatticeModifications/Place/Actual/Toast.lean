module

public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Warranty
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Fresh
import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Spark
import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Allow
import OAI.NumberTheory.Langlands.LatticeModifications.Tender.Ripe.ReadyLot

/-!
# Fresh spark and morning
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

/-- At any inventory, fresh year on a terrain. -/
abbrev fresh (t : Terrain l y) (b : Tray) :=
  autofill (m.ask t) b

abbrev fill (T : I → Terrain l y) (b : I → Tray) : I → (m.script S).Record :=
  fun i => m.fresh (T i) (b i)

lemma fill_sound (b : I → Tray) (hn : ∀ᶠ i in U.f, (b i).Names) :
    ∀ᶠ i in U.f, (m.fill T b i).Sound :=
  hn.mono fun _ hi => autofill_sound _ hi

namespace Warranty
variable [QLinear B.N] {m} (h : m.Warranty s l H)

variable (c : Terrain.Climate U f T t) (ft : Terrain.Fits f t)

include c ft

theorem works
    {A z} (o : Terrain.On U f A z) :
    Agenda.Works (h.plate.film.patch T).agenda U A z :=
  (h.ripe c ft).works_on o

theorem checks {A z} (o : Terrain.On U f A z) (b : I → Tray) :
    Agenda.Checks (h.plate.film.patch T).agenda U (Tender.lot A z)
      (fun i => (m.fill T b i).plan) :=
  autofill_checks o (h.works c ft o) b

variable {A : Badges}

theorem tested (b : I → Tray) (o : Terrain.On U f A (fun i => (b i).badgeZoom)) :
    Tape.Tested U h.plate T (m.fill T b) A :=
  fun _ u => (h.checks c ft o b).pass (.of_forall fun _ => Badges.withZoom_mono u)


theorem morning {q : I → (m.script S).Record} {e : I → ℝ}
    (o : Terrain.On U f A (Tape.filmZoom q))
    (hq : ∀ᶠ i in U.f, (q i).Sound ∧ A ⊆ (q i).tray.badges)
    (ok : Tape.Tested U h.plate T q A)
    (wide : ∃ d : ℝ, 0 < d ∧ ∀ᶠ i in U.f, d ≤ e i) :
    Spark.Morning (h.tape.series q e) U H f T t A where
  climate := c
  valid := o
  member _ := h.member.has
  width := by
    obtain ⟨d,p,w⟩ := wide
    refine ⟨d,p,w.mono fun i hi => ?_⟩
    change d ≤ (Cloud.normalize (e i)).val
    rw [Cloud.normalize_pos (p.trans_le hi)]
    exact hi
  good := by
    rw [← h.fuel]
    exact hq.mono fun _ hi => (m.spark_good h.polished h.charter hi.1 _).mono hi.2
  paid _ u ne := h.spark_paid c ft ne (o.sub u)
    (hq.mono fun _ hi => ⟨hi.1,u.trans hi.2⟩)
    (fun _ v => ok _ (v.trans u)) e

end Warranty
end Actual
end OAI.NumberTheory.Langlands.LatticeModifications.Place
