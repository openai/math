module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Arc
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Presentation
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.Seed

/-!
# Generation in a common spread

L19542–61. Apply `Stage` syntax *on a given sprig*:
finite trees with seed leaves, direct sum and induction on subobjects
or quotients; then the center stage starts from specializations.
A seed leaf is on the literal center of an arc system carrying a seed,
transported via identity. The further identification with any chosen
object via compatible isomorphism is included via the subquotient rule.

`Slot.GenL` and `Slot.GenK` allow such constructions after refinement.
The `liberal` switch: if false we require a compatible presentation on an
arc neighborhood as well (always require it for center objects).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open scoped PowerSeries LaurentSeries
open FormalFlags Function

variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ ℂ}

variable {n : Type} [DecidableEq n] [Fintype n] {D : Desk K}
variable (liberal : Bool)

/-- Conditions on the arc system for a seed leaf. -/
structure PointedArc.Allows (S : PointedArc D) (X : Panel p S.J n) : Prop where
  sound : X.Sound
  center : (X.pull S.sect).Presented
  seeded : X.Seeded
  narrow : liberal = false → X.Presented

variable (p) in
def PointedArc.stage (S : PointedArc D) : Stage K where
  Obj n := Panel p D n
  plus := Panel.sum
  Map X Y M := X.Presented ∧ Y.Presented ∧ ∃ f : X.Map Y, f.dR.map D.val = M
  Seed Y F := ∃ X, S.Allows liberal X ∧ Y = X.pull S.sect ∧ S.HasArcFlag X F

abbrev PointedArc.LaurentGeneration (S : PointedArc D) (X : Panel p D n) (F : ModuleFlag K⸨X⸩ n) : Prop :=
  (S.stage p liberal).GenL X F

abbrev PointedArc.FiberGeneration (S : PointedArc D) (X : Panel p D n) (F : ModuleFlag K n) : Prop :=
  (S.stage p liberal).GenK X F

/-- Laurent-stage generation. -/
def Slot.GenL (X : Slot p K n) (F : ModuleFlag K⸨X⸩ n) : Prop :=
  ∃ (D : Desk K) (h : X.D ≤ D) (S : PointedArc D), S.LaurentGeneration liberal (X.on h) F

/-- Center-stage generation. -/
def Slot.GenK (X : Slot p K n) (F : ModuleFlag K n) : Prop :=
  ∃ (D : Desk K) (h : X.D ≤ D) (S : PointedArc D), S.FiberGeneration liberal (X.on h) F

/-- The Laurent-stage starting flags on a slot, allowing
identification of the center by compatible isomorphism. -/
def Slot.IsSeed (liberal : Bool) (X : Slot p K n) (F : ModuleFlag K⸨X⸩ n) : Prop :=
  ∃ (m : Type) (_ : DecidableEq m) (_ : Fintype m)
    (D : Desk K) (S : PointedArc D) (Y : Panel p S.J m)
    (h : S.Allows liberal Y) (G : ModuleFlag K⸨X⸩ m) (A : Matrix n m K),
    S.HasArcFlag Y G ∧ Slot.Map ⟨D, Y.pull S.sect, h.center⟩ X A ∧
    Function.Bijective A.mulVec ∧ F = G.map (castL A)

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
