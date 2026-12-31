module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Height
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Paint

/-!
# Height discipline for pricing

Basic criterion at a plate for employing its readings in the metering
experiment. Levels in the height bound, and denominators through small
depth, are fixed before taking the scale large. Tags are close to their
residual values through large depth.

We can mimic such readings at a given raw trajectory if the latter
is seen with small archimedean error through testing depth, allowing
first a small color change.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open MGL Matrix Rates
open scoped Matrix.Norms.Operator

variable {F : Type} [Field F] [NumberField F]

structure Metar (S : FieldSetup F) where
  level : Set (FinGL S.n F)
  compact : IsCompact level
  denom : ℕ

namespace Scope.Plate

variable {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
    {a : S.QuakeShape} {r : Bool} (X : l.Plate a r)

structure Weather (F₀ : S.Metar) (s u : ℝ) : Prop where
  realized : X.Realized
  height : toAuto X.h ∈ S.roof F₀.level (pot s 0.030)
  clear : X.Clear F₀.denom (u / cap s)
  shallow : X.Shallow (pot s 0.020 * u)

def Shines (s u ε : ℝ) (t : S.clock.Color) (v : S.clock.Variant)
    (b : Option S.clock.Aux) (j : ℝ) (y : Traj p (S.Idx b)) : Prop :=
  y.Sane ∧ ∃ t' g, (X.path (S.dial t' v) b j).See y g (depth s u) ∧
    dist t' t < ε ∧ ‖g.val - 1‖ < ε

end Scope.Plate
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
