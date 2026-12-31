module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Rack
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Port.Bare
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Rigidity and semicontinuity for polarization

`Anchored` is a mild form of uniform lower semicontinuity when the
passive alphabet varies. Only required at the bare points.
-/

@[expose] public section

open Filter Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Rack

variable (X : Rack) {A B : Alphabet}

/-- Distance after putting two points on separate copies. -/
noncomputable def apartDist (x : X.Cut A) (y : X.Cut B) : ℝ :=
  rdist (X.push (.left A B) x) (X.push (.right A B) y)

/-- If close to its replica, close to a bare point. -/
def Rigid : Prop :=
  ∀ ⦃A⦄ (x : X.Cut A), ∃ y : X.Cut finiteKit.unit,
    rdist x (X.push (.bare A) y) ≤ X.apartDist x x

/-- Lower semicontinuity uniform in the alphabet. -/
def Anchored (f : ∀ ⦃A⦄, X.Cut A → EReal) : Prop :=
  ∀ (x : X.Cut finiteKit.unit) ⦃A : ℕ → Alphabet⦄ (y : ∀ n, X.Cut (A n)) ⦃c : EReal⦄,
    Tendsto (fun n => rdist (y n) (X.push (.bare _) x)) atTop (𝓝 0) →
    Tendsto (fun n => f (y n)) atTop (𝓝 c) →
    f x ≤ c

end OAI.NumberTheory.Langlands.GaloisReciprocity.Rack
