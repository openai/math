module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Plate.WidePlate
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Variable.Grows
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Plate
import OAI.NumberTheory.Langlands.Cloud.WidenCloud

/-!
# Growth for the actual plate
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Place

open scoped WindowOp
open Cloud

variable [Wires.ExtensionKit.{0,0}]

private lemma widen (A : Cloud) [QLinear A.C] (x y : ℝ) (hx : 0 < x) (h : x ≤ y) :
    ∃ s : Bench.Eye.Slide (A.armor.eye (normalize x)) (A.armor.eye (normalize y)),
      s.Valid (x / y) := by
  rw [normalize_pos hx, normalize_pos (hx.trans_le h)]
  exact ⟨_, A.slide_valid h⟩

variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop} [QLinear B.N]
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {g : Foundry B S} {p : Nat.Primes}

attribute [local instance] Podium.minusQ

lemma Actual.grows (m : Actual B p) (h : m.Polished) (s : g.Shop) (l : S.Scope p) :
    (m.plate h s l).wideService.reel.Grows id := by
  intro x y hx hxy
  exact widen m.toPodium.A.op x y hx hxy

end OAI.NumberTheory.Langlands.LatticeModifications.Place
