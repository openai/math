module

public import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.Range
public import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.Parlor
public import OAI.NumberTheory.Langlands.LatticeModifications.Dusk.Watch.Stellar.DuskStellar
import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.Chorus
import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.Range.Gyre
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit.MaxClosure
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.DulcimerBase
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveDiagActual.DiagActual
import OAI.NumberTheory.Langlands.FundamentalCurve.Atlas
import OAI.NumberTheory.Langlands.RankQuotClosure
import OAI.NumberTheory.Langlands.Fr.API.Full
import OAI.NumberTheory.Langlands.Cyc.Potential
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.StageAPI.Finish
import OAI.NumberTheory.Langlands.Digit.ShellClosure
import OAI.NumberTheory.Langlands.LatticeModifications.BridgeClosed
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alias

/-!
# The stellar lookout
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Twilight

open FieldSetup Supply _root_.Filter
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p}

open ArithmeticIntersections Arith FundamentalCurve ArithmeticShtukas GlobalLanglandsGroup Dawnfold Dusk
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
variable {W : Palace S} {T : Tower W.B} [T.ProductLaws]
  [LevelPolicy T.K]
variable {a : Watch W T}

variable [VelocityKit.{0}] [W.Excellent] [T.Valid] [HasPicard T.K]

variable {wanted : Visitor W T → Prop}

theorem range_of_parlor (h : a.Stellar) (parlor : Parlor a wanted) :
    Range a wanted := by
  have := haveTrajectory
  have := HaveDiagActual.proved
  have := HaveAtlas.proved
  have := Digit.shellAPI
  have : Rates.StageAPI.{0} := Rates.StageAPI.closed
  have : ∀ p : Nat.Primes, Fr.API p := fun _ => Fr.API.proved _
  have : ∀ p : Nat.Primes, Cyc.PotentialLaw p := fun _ => Cyc.potentialLaw _
  have := S.instrumentLaw
  have : HaveBridge := haveBridge
  let := h.second
  obtain ⟨A,hA,_⟩ := HaveAtlas.valid T
  refine fun {_} z => chorus h parlor ⟨A,hA⟩ ?_ z
  intro E H sub multi tuned
  have hE : (pit W T).Multitalented E (gal W T).H := multi.restrict sub
  exact Pit.reception hE tuned _
    (fun x => Tower.Lock.cover_far _ _ x) (fun x => Tower.Lock.cover_far_axis _ _ _ x)

theorem outlook (h : a.Stellar) : a.Outlook := by
  have hr : Range a (fun v => ∃ d, v = Visitor.plain d) :=
    fun z => range_of_parlor h (parlor_plain h.forecast) z
  exact fun {_} z => hr.outlook (fun d => ⟨d,rfl⟩) z

end OAI.NumberTheory.Langlands.LatticeModifications.Twilight
