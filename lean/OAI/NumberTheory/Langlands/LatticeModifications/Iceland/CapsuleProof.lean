module

public import OAI.NumberTheory.Langlands.LatticeModifications.IcelandCapsule
public import OAI.NumberTheory.Langlands.LatticeModifications.Iceland.Frostline
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Morning
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Desk
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Core
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Cloister
import OAI.NumberTheory.Langlands.LatticeModifications.EntryPoints
import OAI.NumberTheory.Langlands.FunctorStrict

/-! # Issuing the Iceland capsule -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iceland
open Supply ArithmeticIntersections Arith Solo Exchange Borealis Tramline
open Emission DG Pair Illum Cryos

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]
  [Reamp.{0}] [Serre.Available.{0}] [Db.Law] [BUP.Law]
  [SealLaw] [DayLaw] [CoreLaw]
  {W : Palace S} [W.Installed] [Solo.Desk W] [Morning W]
  {I : Type} {U : UFrame I} [U.CI] {H : Plaza.Station W U} [VaporAPI H.star.H U]

variable (bl : Blizzard) (fr : Frostline) (be : Beacon H.star.H)
    {D : Daylight S} {r : Wall.Reservoir} (site : H.Site D r)

include bl fr be site

private theorem embassy {e : H.spool} {F : Face} {wide}
    (ne : F.Nonempty)
    (fit : (H.p.patch I).Fits ⊤ F H.P.face H.i)
    (X : Bare e F H.recd .full wide) :
    Embassy H X := by
  have ring := site.viable.duty.toAwake.ringing site.ci ne (fit.pal.1.trans fit.pal.2)
  have bright := Morning.bright H.p site.attained
  constructor
  · exact (bl.surface bright ring fit X.finder X.mount X.lens X.isOpen).cert
  intro ice k g hz fits t up v
  have w := ice.wired up hz fits
  refine ⟨w.throttle_good, fun p directs b ↦ Album.SetUp.identify_row
    _ p t ice.ready.link w b _ (ice.shows t p up directs b), ?_⟩
  suffices all : ∀ (N : Ac.{0}) [Tensor N] [Abel N] [Measured N] [TensorMeasured N] [AllLengths N]
      (j : TFun N H.star.H), Greeting j → Mission H g v j by
    have len : AllLengths H.star.H := Morning.lengths H.p
    have := Morning.neutralLengths (W := W)
    exact ⟨all _ _ ⟨fun _ ↦ rfl, bright.current.join, bright.rote⟩,
      all _ _ (Morning.dawn H.p)⟩
  intro N _ _ _ _ _ j greet
  constructor
  · intro hc
    obtain ⟨_, age⟩ := ring.once.grown fit
    have movie := (CoreLaw.day bright.inert age .full).movie X.finder
    have complete := (age.lights .full).ready.seated .full hz
    have greet' : Greeting (j.seq (.id _)) := by rwa [TFun.seq_id]
    have grade := be.validate X.mount X.lens X.isOpen _ _ bright.current movie.lively greet' hc _ hz fits.projects
    unfold device
    rw [motor_nozzle]
    exact ⟨grade.1, grade.2 ⟨complete.direct trivial, complete.inverse trivial⟩⟩
  · intro _ _ _ _ _ _ χ h L bora hc cost
    exact earn X.finder hz fits ice.toReload up (fr.bora bora hc greet) cost

public theorem embassies :
    (∀ {e : H.spool} (X : H.X .full e), Embassy H X) ∧
    (∀ {e : H.spool} (Y : H.Y .full e), Embassy H Y) :=
  ⟨fun X ↦ embassy bl fr be site H.nonemptyX site.fitsX X,
    fun Y ↦ embassy bl fr be site H.nonemptyY site.fitsY Y⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Iceland
