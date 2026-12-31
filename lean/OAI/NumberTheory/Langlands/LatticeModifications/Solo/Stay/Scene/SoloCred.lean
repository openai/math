module
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Active
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Seat.Password
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Scene
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.SoloBox

/-!
# Credential for a stationary appointment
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


variable [VelocityKit.{0}]
variable {P t θ j D} {I : Type} {U : UFrame I}

lemma Scene.cred (h : P.Scene t θ j D)
    {d : Deck U} {m} (a : (P.pulp t).RankDeck θ.pair.face d m) :
    (P.role d m).Credential (P.office t U) D θ where
  covers := a.covers
  sky := h.skies _
  cordial :=
    { season := (h.skies _).season
      after := fun _ _ => .of_forall fun _ => (h.skies _).season
      quotients := (h.vi.toFits.brief _).quotients }
  pos := (P.pulp t).vol_pos

lemma Scene.patron (h : P.Scene t θ j D)
    {d : Deck U} {m} (a : (P.pulp t).RankDeck θ.pair.face d m) :
    (P.role d m).Patron (P.office t U) D θ j (P.fee t θ j) :=
  (h.cred a).patron P.strong h.pos

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay
