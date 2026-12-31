module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Priest
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Delight
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Career.ReadsTatted.Token
public import OAI.NumberTheory.Langlands.LatticeModifications.Stock
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Delight.Autograph

/-!
# Priest mechanism for a single donor

Desk supplies the rank dress and viability. Port for this donor
and fairness then give clearance for every pulse request, independently
of booked claim. Delight on a single donor provides the tattoo
needed to pass from booking to activation; a separate opening law
(input here) realizes this passage.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

open ArithmeticShtukas

set_option autoImplicit false

open ArithmeticIntersections Arith Supply Solo

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}
variable [Reamp.{0}] [Serre.Available.{0}] {I : Type}
variable [VelocityKit.{0}]

abbrev Station.OnSkin {U : UFrame I} (H : Station W U) :=
  ((H.P.role {H.i.card} H.recd).series H.θ.pair).ReadsTatted
    ((H.P.office H.t U).meeting H.θ 1) H.σ.Wide

/-- Passage from booking and tattoo to an open station. -/
def TattooOpens (W : Palace S) (r : Wall.Reservoir) (D : Daylight S) : Prop :=
  ∀ {I : Type} {U : UFrame I} (H : Station W U),
    H.Prepared D r → H.OnSkin → H.Open D r

variable {D : Daylight S} {r : Wall.Reservoir} {c : Census}

namespace Vintner

variable {X : Vintner W} (fair : X.site.Fair D r X.face)
  (d : X.Suit) {U : UFrame I} (i : X.Pad d U)
include fair

lemma full (pier : X.donor.Pier D r c)
    (a : X.Recipe d i) : (X.station d i a).Full D r := by
  intro b v
  have gate := fair.harmonious.gate fair.sky.siteGood b
  have issued := (Donor.single_buys d X.face X.sched X.offset pier gate).issue v
  cases b <;> exact issued

variable (serve : X.donor.SelfService)
include serve

omit [Reamp] [Serre.Available] in
lemma play : (X.pulp d).Viable := by
  have ne : X.face.Nonempty :=
    ⟨_, fair.sky.sub (Finset.mem_union_right _ X.site.θ.right.property)⟩
  exact X.viable d serve ne fair.sky.fit

variable [W.toAtrium.Stocked]

lemma locate [U.CI] (apt : X.Apt d i)
    (a : X.Recipe d i) : (X.station d i a).Site D r := by
  have v := play fair d serve
  exact ⟨fair, v, (W.toAtrium.stored X.donor.p X.donor.e).attained,
    apt, inferInstance⟩

lemma prepare [U.CI] (apt : X.Apt d i) (g : Gig.Delight W D) :
    ∃ a, (X.station d i a).Prepared D r ∧ (X.station d i a).OnSkin := by
  -- Site conditions only use the stop, not the recipe.
  have loc := locate fair d i serve apt
  have start := loc ⟨fun _ _ _ => ⊥⟩
  obtain ⟨r, booking, onSkin⟩ := g.single
    (P := X.donor) (dress := d) (t := X.site.t) (θ := X.site.θ)
    (face := X.face) (sched := X.sched) (δ := X.offset) start.scene start.rank
  exact ⟨_, ⟨loc r, booking⟩, onSkin⟩

end Vintner

theorem bless [W.toAtrium.Stocked] (desk : ∀ A : Donor W, A.SelfService)
    (port : Port W D r c) (g : Gig.Delight W D) (opens : TattooOpens W r D) :
    Priest W r D := by
  intro X fair
  have serve := desk X.donor
  refine {
    available := serve.suit
    viable := fun d => Vintner.play fair d serve
    full := fun d _ _ i a => Vintner.full fair d i (port X.donor) a
    opens := ?_
    campaign := ?_
  }
  · intro d I U i ci apt
    obtain ⟨a, prepared, onSkin⟩ := Vintner.prepare fair d i serve apt g
    exact ⟨a, opens _ prepared onSkin⟩
  · intro d I U deck m ci k
    have scene : (X.stay d).Scene X.site.t X.site.θ 1 D :=
      ⟨fair.sky, Vintner.play fair d serve, zero_lt_one⟩
    obtain ⟨a, booked, _aux⟩ := g.single
      (P := X.donor) (dress := d) (t := X.site.t) (θ := X.site.θ)
      (face := X.face) (sched := X.sched) (δ := X.offset) scene k
    exact ⟨a, booked⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
