module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Cruise
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Desk
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Direct.Project

/-! The specialization certificate of an X-chamber. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Direct

open ArithmeticShtukas

open Supply Emission Filter

set_option backward.isDefEq.lazyProjDelta false

open Rush Solo ArithmeticIntersections Arith Couture

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S} [W.Installed]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

/-- The approved stations for any actual-year tour. -/
abbrev screen (P : Pulp W) (V : UFrame J) (G : Face) (w : J → ℝ) :
    Provenance.Roll (P.script.theme _) V :=
  fun d n => P.ActDeck G d n w

abbrev shutter (w : J → ℝ) : StageIdx J → ℝ := w ∘ Sigma.fst

/-- Authentication credential for `P.direct`. -/
structure Certificate (P : Pulp W) (G : Face) (b : U.Branch V) (w : J → ℝ)
    (i : P.SeatPad U) (m : Seal.Mode) : Prop where
  rank : P.RankDeck G {i.card} i.data
  full : Function.Bijective ((P.seat.years I).lot U G i.data).grain
  staged : P.Done (Rush.staged b) (shutter w)
  stills : ∀ᶠ j in V.f, P.ActDeck G {(P.terminal P.pol).card} (P.terminal P.pol).data
    (fun _ => w j)
  work : ProjectsTo (P.film P.pol) (bareDepot _ m) (P.seat.dials I) (P.plate P.pol).dials
    P.degree G P.face (P.pose J) w (screen P (stage V) G (shutter w))
    (P.step P.pol b w) i (P.toll G)
    (P.direct P.pol (bareDepot _ m) G b w i)

variable [Desk W] [BareLaw] [Theme.GrowLaw] [CableKit]
variable {P : Pulp W} {G : Face} {b : U.Branch V} {w : J → ℝ} {i : P.SeatPad U}

theorem certified (v : P.Viable) (ne : G.Nonempty)
    (far : b.Far w) (fits : (P.patch I).Fits ⊤ G P.face i) (m : Seal.Mode) :
    Certificate P G b w i m where
  rank := Pulp.rankDeck fits ne
  full :=
    Equiv.bijective ⟨_, fun g => ⟨g.w, g.width, g.aux⟩, fun _ => rfl, fun _ => rfl⟩
  staged := v.duty.done (far.post (stageStep V))
  stills := (far.lim.eventually (eventually_ge_atTop 1)).mono
    fun _ h => v.duty.actDeck_terminal (fits.pal.1.trans fits.pal.2) ne h
  work := by
    refine projects_to (BareLaw.valid _ m).toBasicLaw ne (v.duty.finale far) fits ?_
    intro d n under ok covers
    exact ⟨⟨ne, under, covers⟩, ok,
      (far.post (stageStep V)).lim.eventually (eventually_ge_atTop 1)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Direct
