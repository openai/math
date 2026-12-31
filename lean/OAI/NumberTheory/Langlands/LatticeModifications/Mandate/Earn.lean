module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.ULaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Printing
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Writ
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.PierLaw.Pier
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Bit
import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.WheelTint
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.AgeFacts

/-!
# Activation of the unary chest
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mandate

open Supply Custodian
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type}

open PIT Peak Ministry
variable {P : Site l y}

lemma reinsProof [PrintingKit] [Period.WritKit]
    {M : Machine I} {r : Cab M P} {H : Head P}
    (good : P.Good)
    (d X j h) (opened : (r.till H d X).Opened)
    (posted : (r.till H d X).deposit.Posted)
    (width : ∀ i, (r.h i).width = r.W)
    (i : Job M) (turret mount)
    (T : Track H) {Ω : Worth.Mask S} (σ : Summit T.path Ω) :
    let Q := r.floor (σ.eagle H.k)
    Q.Bonus →
    Q.Reins (v := ⟨i.wharf r.wheel, turret, r.paid.mask, mount⟩)
      (H.price d X) d (r.caller H d X j h) := by
  intro Q bonus
  let v : Arena H.table.forecourt.form M :=
    ⟨i.wharf r.wheel, turret, r.paid.mask, mount⟩
  let R := H.k.province
  let k := Period.Knobs.stay (r.station (P.side d))
  let per (G) : Custodian.Period (k.turn { v.wheel with F := G }) r.h R.O :=
    { r.period R d with paint := (R.legend y (P.s.slot d)).paint P.t G }
  exact Floor.bit (v := v) (Q := Q) bonus width k per rfl
    (r.side good d).symm (good.slot_side d)
    (H.counter d X) (H.price d X) r.sun j.roles j.region h opened posted

open Author Lander Teller

namespace Year

variable {U : UFrame I} {K : Ac.{0}} [Tensor K] {E : Costumer K}
    {σ : Script} {T : Plate l E σ}
    [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {D : Vox R p C} {x : Tape T D} {b : Album x U}
    {a : Year b P} {H : Head P} {border : Legend.Patch l}

abbrev photo (a : Year b P) (H : Head P) (d : Bool) : a.snap.Photo where
  j := P.s.slot d
  g := P.side d
  B := H.table.forecourt
  stage := H.stage d

namespace Approved

variable (g : a.Approved H border)
include g

lemma session (d) : (a.photo H d).Session border where
  active := g.lit d
  clear := by
    obtain ⟨f, c, sub⟩ := g.current.clear
    exact ⟨f, c, (P.side_sub d).trans sub⟩

lemma daybreak (d) : ∃ k, Daybreak U a.cab.kit (P.side d) k := by
  obtain ⟨_, _, t, _⟩ := g.ages d
  exact ⟨_, t.decks.daybreak⟩

lemma adjusted (d) : (a.cab.station (P.side d)).Adjusted := by
  obtain ⟨_, _, t, _⟩ := g.ages d
  exact Theme.Records.adjusted t.decks

lemma basic (d) :
    ((Job.year b.run.years a.m).wharf (a.cab.station (P.side d))).Basic := by
  obtain ⟨_, _, t, _⟩ := g.ages d
  exact t.basic.toBasic

lemma valid : (Job.year b.run.years a.m).Valid U :=
  let w := g.basic false
  ⟨w.bank, w.roles, w.exterior_bank, w.exterior_roles⟩

lemma registered (d X n)
    (age : ∃ deck, b.run.years.Age U b.run.buttons n deck (P.side d) a.m)
    (dim : n (P.s.slot d) = S.clock.totalDim) :
    b.run.Registered (m := a.m) (U := U) (a.cab.till H d X) n :=
  g.folio.registered (g.session d) (H.ok d X) g.ci age dim

lemma reg (d X) :
    ∃ n, b.run.Registered (m := a.m) (U := U) (a.cab.till H d X) n := by
  obtain ⟨n, _, t, dim⟩ := g.ages d
  exact ⟨n, g.registered d X n ⟨_, t⟩ dim⟩

variable [Period.TillKit]

lemma window (d X) {j : Job _} (hj : j.Valid U) :
    (a.cab.till H d X).deposit.Window (j.wharf (a.cab.station (P.side d))) := by
  obtain ⟨_, r⟩ := g.reg d X
  have f := r.fits
  have w := g.basic d
  exact ⟨f.toPosted,
    ⟨w.stock, w.guard, hj.bank, hj.roles, hj.exterior_bank, hj.exterior_roles⟩,
    g.ci, rfl, f.aboard, f.floor⟩

lemma financed [Period.WritKit] [PrintingKit] [PierLaw] [Serre.Available.{0}] :
    a.cab.Chest H where
  opened d X := (g.reg d X).choose_spec.opened
  posted d X := (g.reg d X).choose_spec.fits.toPosted
  daybreak := g.daybreak
  adjusted := g.adjusted
  window := g.window
  fullBond d X _ _ hj := (PierLaw.window (g.window d X hj) (g.daybreak d)).2.1
  rich d X _ _ hj := by
    rw [← (g.lit d).honest.dim]
    exact (PierLaw.window (g.window d X hj) (g.daybreak d)).2.2
  reins d X j h i turret mount := by
    obtain ⟨_, u⟩ := g.reg d X
    exact reinsProof g.current.good d X j h u.opened u.fits.toPosted u.ground.width
      i turret mount

end Approved
end Year

public theorem earn [Period.TillKit] [Period.WritKit] [PrintingKit]
    [PierLaw] [Serre.Available.{0}] : UnaryLaw where
  grant g := {
    chest := g.financed
    fits d X n age dim := (g.registered d X n age dim).fits
    valid := g.valid
  }

end OAI.NumberTheory.Langlands.LatticeModifications.Mandate
