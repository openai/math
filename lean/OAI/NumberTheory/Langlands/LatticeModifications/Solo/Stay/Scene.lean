module
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Passive
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Tune

/-!
# Weather eligibility for a stationary appointment

A scene fixes viable wires together with the pitch, panel, and price
requirements for stationary terrain. It does not choose a deck or width.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay
open ArithmeticIntersections Arith Supply Emission ArithmeticShtukas Choreo

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}
variable (P : Stay W) {a : S.QuakeShape} (t : Terrain P.l fun _ => a)
  (θ : Tune P.l a) (j : ℚ) (D : Daylight S)

abbrev fee (x : PIT.Qty) : ℝ :=
  (θ.dial j).price t x / P.vol^2

variable [VelocityKit.{0}]

structure Scene : Prop where
  sky : θ.Sky D (⟨pure ()⟩ : UFrame Unit) P.face (fun _ => t) t
  vi : (P.pulp t).Viable
  pos : 0 < j

variable {P t θ j D} {I : Type}

lemma Scene.skies (h : P.Scene t θ j D) (U : UFrame I) :
    θ.Sky D U P.face (fun _ => t) t :=
  h.sky.reindex ⟨fun _ => (),Filter.tendsto_pure.2 (.of_forall fun _ => rfl)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay
