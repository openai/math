module

public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Parade.Display
public import OAI.NumberTheory.Langlands.LatticeModifications.Ride.Poster
public import OAI.NumberTheory.Langlands.LatticeModifications.ProvinceDawn
public import OAI.NumberTheory.Langlands.LatticeModifications.Perennial

/-!
# The actual ride in each applicable epoch

In-season, using a viewport wide enough for the Gear. With the
capsule Base condition, the ride rises; this pays the stickers at
their Fiscal value, not just a bound.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Worth

open Filter Supply Custodian PIT
variable {F : Type} [Field F] [NumberField F] [GenericKit.{0}] [VelocityKit.{0}]
  {K : LabelKit} {R : RateAtlas K} {q : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope q} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {M : Machine I} {p : Lamps M} {h : Holders p} {b : Books h.gears}
variable {H : Fleet R q} {t : Terrain l y} {P : Parade H t b} {D : Deck U} {i : I}

abbrev Bus (H : Fleet R q) (l : S.Scope q) := Ride H (fun x : l.Quake => x.InSeason)

def Bases [Serre.Available.{0}] (H : Fleet R q) (l : S.Scope q) : Prop :=
  ∀ d : Bus H l, d.Base

namespace Parade

variable (o : P.Day D i)

namespace Day

abbrev ride : Bus H l where
  y := y
  I := I
  U := D.epoch.inn i
  ci := o.ci
  C _ := P.C
  q _ := P.v
  member _ := o.member
  f := P.f
  T _ := t
  t := t
  z := P.z
  mask := (D.tray i).badges
  climate := o.morning.climate
  fits := o.fits.inSeason
  valid := o.morning.valid
  v := letI := o.ci; Ride.viewport _ h.gears
  width _ := rfl

abbrev train : o.ride.Train h.gears b := P.light

lemma rise [Serre.Available.{0}] (bases : Bases H l) : Ride.Rise o.train where
  base := bases _
  allows := Eventually.of_forall fun _ => le_max_right ..
  morning := o.morning

end Day

variable {J : Type*} {Z : Finset ℕ} {f : Face}
  {site : {A : Finset ℕ} → A = Z → t.venue.Pose A → J}
  {z : Booklet h b J}
  (g : P.Prints f Z site z)
  {α : Badges}

namespace Prints

include g

lemma listed (hα : payOK f (D.tray i) α) : Spark.Listed (D.tray i).badges Z α where
  sub := hα.subset
  ne := Finset.image_nonempty.mp (show α.slots.Nonempty by rw [hα.slots,g.slots]; exact g.ne)
  slots := hα.slots.trans g.slots

lemma reg_day (hα : payOK f (D.tray i) α) :
    reg D z i α = o.ride.journal (A := α)
      (fun _ => site (g.listed hα).slots) o.train := by
  unfold Worth.reg Booklet.wallet Ride.journal Spark.reg
  exact congrArg Register.mk (funext (g.acct _ _))

include o in
lemma fiscal [Serre.Available.{0}] (bases : Bases H l)
    (hα : payOK f (D.tray i) α) :
    (reg D z i α).Fiscal (t.sched.harvest α) := by
  rw [g.reg_day o hα]
  exact (o.rise bases).journal_fiscal hα.subset (g.listed hα).ne

lemma deep (hr : P.Ready D) {c : ℝ} (hc : 0 ≤ c) :
    ∀ᶠ i in U.f, ∀ α, payOK f (D.tray i) α → (reg D z i α).crate.Deep c := by
  filter_upwards [hr.days, hr.deep c] with i o w α hα
  rw [g.reg_day o hα]
  exact ⟨hc, w.mono fun j h => (one_mul c).le.trans h⟩

end Prints

end Parade
end OAI.NumberTheory.Langlands.LatticeModifications.Worth
