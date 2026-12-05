module

public import OAI.Yamabe.Monopole.AlmostKahlerDef
public import OAI.Yamabe.Monopole.SpinAxes
public import OAI.Yamabe.Manifolds.Solder.FrameConnection

namespace OAI

/-!
# The spin-connection correction determined by bare torsion

The correction is characterized in any frame by how its action alternates
on the forms ω, β in the tripod, an invertible linear system when the
geometry is valid. Taking its unique solution realizes the prescribed
positive spin connection; the correction vanishes on negative spin.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace Yamabe.Monopole.TwistedAlmostKahler
open Manifolds

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
open scoped Yamabe.NormedInstances

namespace Correction

/-- Infinitesimal action on a two-form, via the current solder. -/
def act {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (θ : E →L[ℝ] E4) (t : Lie SO4) (ω : Alternating E V 2) (x y : E) : V :=
  let A := θ.inverse ∘L (OrthogonalAction.actionDerivative SO4 E4 t) ∘L θ;
  -ω ![A x, y] - ω ![x, A y]

/-- Alternated action of a one-form on a two-form. -/
def cycle {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (θ : E →L[ℝ] E4) (T : E →L[ℝ] Lie SO4) (ω : Alternating E V 2) (x y z : E) : V :=
  act θ (T x) ω y z + act θ (T y) ω z x + act θ (T z) ω x y

/-- Linear constraints. -/
def Fits (a : TwistedAlmostKahler E) (θ : E →L[ℝ] E4) (T : E →L[ℝ] Lie SO4) : Prop :=
  (∀ x, (T x).2 = 0) ∧
    ∀ ω β N₀ N, (ω, β, N₀, N) ∈ a.formOrbit → ∀ x y z,
      cycle θ T ω x y z = 0 ∧ cycle θ T β x y z = -N₀ ![x, y, z]

end Correction

open Classical in
/-- Correction to Levi–Civita, positive component only. -/
@[irreducible]
def adjust (a : TwistedAlmostKahler E) (θ : E →L[ℝ] E4) : E →L[ℝ] Lie SO4 :=
  if h : ∃! T, Correction.Fits a θ T then h.exists.choose else 0

variable {X : Type} [TopologicalSpace X] [Space X] [Model X E]

/-- Connection of the calibrated equation. -/
def conn (P : Bundle X SO4) (θ : Solder X E4) (a : X → TwistedAlmostKahler E) : Connection X SO4 :=
  θ.leviCivita P + fun x => adjust (a x) (θ x)

end Yamabe.Monopole.TwistedAlmostKahler

end

end OAI
