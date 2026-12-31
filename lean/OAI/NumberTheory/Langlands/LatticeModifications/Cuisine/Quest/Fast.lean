module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Roll
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Year.Roadtrip
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.License
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.EnvelopeLaw.Envelope
import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Site.Good.Lane
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Hail

/-!
# Anchor payment via nearby faster drives

The annual dividend, thus KS anchor payment, can be recovered
via nearby faster rational velocities.

* Use a roll, not just a mint. As velocities vary, we keep
  one and the same unary payroll: its step credentials don't
  change when we drive.
* When it comes to redeeming at the binary station, pin down
  the cube and use envelope redemption. On an admissible width
  range we have snow, even uniformly for nearby rational drives,
  by clearance with the same booth price. Thus we can pass to
  the limit with good fees there. And we have one-sided kernel
  comparison.
* At rational velocities themselves, simply use the actual roll,
  with no loss for the activation via wage pivot itself.

The strengthening comment on `Roll` refers to the at-the-drive
anchor claim (the pre-real-velocity `AnnualAnchor.ground`, using
plot approvals at the speed under consideration, not a continuum
of counterfactuals); strengthening the *conclusion* beyond Anchor
is just what we need to keep the payroll.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest

set_option autoImplicit false

open Mandate PIT Supply Filter _root_.Topology
open scoped Ac

namespace Fast

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {I : Type} [Serre.Available.{0}]
    {P : Site l y}

section

variable {M : Machine I} {r : Cab M P} {H : Head P}

theorem roll [EnvelopeLaw] [License]
    (good : P.Good)
    (rides : ∀ w, (P.drive w).Good → (P.drive w).s.Rational →
      (∃ c, Rich (r.drive w) c) ∧ Roll (r.drive w) (H.drive w)) :
    Roll r H := by
  by_cases rat : P.s.Rational
  · exact (rides P.s.w good rat).2
  obtain ⟨v, tends, fast, rational⟩ := rat_descenders P.s.w
  have near : ∀ᶠ i in atTop, (P.drive (v i)).Good :=
    (tends.eventually good.drive_rat).mono fun i h => h (rational i)
  refine ⟨fun d X z ray => ?_⟩
  have rolls : ∀ᶠ i in atTop, Roll (r.drive (v i)) (H.drive (v i)) :=
    near.mono fun i h => (rides _ h (rational i)).2
  constructor
  · -- unary payroll is unchanged
    obtain ⟨i, roll⟩ := rolls.exists
    exact (roll.stock d X z ray).payroll
  -- redemption
  intro c g j wide shines clear pos pay n Y E f paid
  -- To license this particular curtain, we use fairness from `shines`:
  -- the rest can be borrowed from any rich curtain there.
  have cab : GoodCab r c := by
    refine ⟨good, ?_⟩
    filter_upwards [good.drive_rat] with w h rat
    obtain ⟨t, rich⟩ := (rides w (h rat) rat).1
    have s := shines.fair
    exact ⟨⟨s.toGlass, s.ci, s.full, s.fits⟩, rich.aboard, rich.all⟩
  have snow (w) (a : (P.drive w).Good) (b : (P.drive w).Clear g)
      (x) (hx : P.F.White x) (ok : wide x) : Snow (P.drive w) j x :=
    snow_of_clear a b pos hx (pay x ok hx).i (pay x ok hx).k
  have rides' : ∀ᶠ i in atTop, GoodCab (r.drive (v i)) c ∧ (P.drive (v i)).Clear g := by
    filter_upwards [near, tends.eventually cab.drive, tends.eventually clear.drive]
      with i g' gc cg
    exact ⟨gc g', cg⟩
  have : (station r).U.CI := shines.fair.ci
  -- Pass the binary station payments in the envelope.
  refine EnvelopeLaw.redeem
    (l := atTop)
    (r' := fun i => recipe (r.drive (v i)) c j)
    (fee' := fun i => fee (P.drive (v i)) j)
    (shines.good_on (snow P.s.w good clear)) ?_ ?_ ?_ ray.nonneg ?_
  · filter_upwards [rides'] with i h
    exact (License.shines h.1 j).good_on (snow _ h.1.1 h.2)
  · exact fun x _ m =>
      (fee_cont good.sane.native.pos j x m).tendsto.comp tends
  · intro x hx _ _ _ _ swell
    filter_upwards [rides'] with i h
    exact License.mono cab h.1 (fun k => (fast i k).le)
      (snow P.s.w good clear x swell.white hx)
      (snow _ h.1.1 h.2 x swell.white hx) swell
  · filter_upwards [rides', rolls] with i h b
    exact (b.stock d X z ray).redeem (License.shines h.1 j) h.2 pos
      (fun x hx w => ⟨(pay x hx w).i, (pay x hx w).k⟩) paid

end

open Lander Author

theorem ground [RollLaw] [EnvelopeLaw] [License]
    {U : UFrame I} {K : Ac.{0}} [Tensor K] {E : Costumer K}
    {σ : Script} {T : Lander.Plate l E σ}
    [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {D : Vox R p C} {x : Lander.Tape T D} {b : Album x U}
    {a : Year b P} {H : Head P} {c : Census} {g : Sovereign} :
    P.Good → H.Enough c g.min →
    (∀ w, (P.drive w).Good → (P.drive w).s.Rational →
      (a.drive w).Active c g ∧
      (∃ t, Rich (a.drive w).cab t) ∧
      ∀ Ω, 0 < Worth.mass Ω Ω → ∃ T σ, (Plot.mk (H.drive w) T Ω σ).Approved c g) →
    Anchor a.cab := by
  intro good enough runs
  apply Roll.anchor (H := H)
  apply roll good
  intro w gw rat
  rw [← Year.cab_drive]
  obtain ⟨active, rich, votes⟩ := runs w gw rat
  exact ⟨rich, RollLaw.ground active (enough.drive w) votes⟩

end Fast
end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest
