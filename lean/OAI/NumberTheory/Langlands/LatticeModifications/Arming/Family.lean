module

public import OAI.NumberTheory.Langlands.LatticeModifications.Arming.Faster
public import OAI.NumberTheory.Langlands.LatticeModifications.Arming.Equipment
import OAI.NumberTheory.Langlands.LatticeModifications.EmissionCanopy

/-! Family of systems. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Arming

set_option autoImplicit false
open ArithmeticIntersections Arith DG Solo Supply Pair.Illum

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
  [Reamp.{0}] [Serre.Available.{0}] [Db.Law]
  [VelocityKit.{0}] {W : Palace S}

public theorem family [CoreLaw] [ZenithLaw] [CastLaw] [CanvasLaw]
    {P : Pulp W} (awake : P.Awake) (policies : Policies P)
    {F : Face} (ne : F.Nonempty) (sub : F ⊆ P.face)
    {j : ℕ} (slot : F.slots = {j})
    (nominal : ∀ {I : Type} {U : UFrame I} {q : P.SeatPad U},
      (P.patch I).Fits ⊤ F P.face q → ∀ c,
      ((P.seat.years I).venue U c F q.data).P.Nominal (P.panels F)) :
    Faster P F where
  toPolicies := policies
  viable := awake.toViable
  dimension := by simp [Face.light, slot, Pulp.degree]
  pad {I U} t vt :=
    ⟨_, rfl, ((awake.dawn U).sunrise ⊤).landing sub vt 0⟩
  use_deck r :=
    ⟨r.age awake, equipped (r.age awake) policies.bright.inert⟩
  use_pad fit :=
    ⟨Pulp.rankDeck fit ne, nominal fit⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Arming
