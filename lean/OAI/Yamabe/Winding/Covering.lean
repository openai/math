module
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.UnitInterval

namespace OAI

/-!
A choice of lift and winding element. Definitions do not require a proof of covering-map
properties or even continuity. See Wind for lemmas.
-/

public noncomputable section

open scoped unitInterval
namespace Yamabe.Winding

/-- Choose a lift with chosen basepoint, if possible. -/
def lift {X G H : Type*} [TopologicalSpace X] [TopologicalSpace G]
    (p : G → H) (f : X → H) (x : X) (b : G) : X → G :=
  letI : Nonempty (X → G) := ⟨fun _ => b⟩
  Classical.epsilon fun g => Continuous g ∧ g x = b ∧ ∀ y, p (g y) = f y

lemma lift_spec {X G H : Type*} [TopologicalSpace X] [TopologicalSpace G]
    {p : G → H} {f : X → H} {x : X} {b : G}
    (h : ∃ g : X → G, Continuous g ∧ g x = b ∧ ∀ y, p (g y) = f y) :
    Continuous (lift p f x b) ∧ lift p f x b x = b ∧ ∀ y, p (lift p f x b y) = f y :=
  Classical.epsilon_spec h

/-- Endpoint of the lift of the based path normalized on the left. -/
@[expose] def liftedEndpoint {G H : Type*} [TopologicalSpace G] [One G] [Group H]
    (p : G → H) (γ : I → H) : G :=
  lift p (fun t => (γ 0)⁻¹ * γ t) 0 1 1

end Yamabe.Winding

end

end OAI
