module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Ignition

/-!
# A yearwise specialization recipe for an Actual mission

A mission to Actual can use this format for cable and emission data.
Each target year carries a motion parameter; the partner in the old
year sees a whole family. Width-independent on the cable side.
The specialization arrow itself uses that motion parameter family
and widths; no internal travel choices are needed to specify it.

In particular:
* For horizontal Generic exposure: motion h driving the exposure.
* For horizontal Regular: motion parameter `Unit`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rush
open Emission
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {S T : Script} [Serre.Available.{0}]

/-- Coefficient-level hookup, one year to a family. -/
structure Hitch (M : Type*) (x : Year K S) (z : ℝ → Year K T) where
  reel {J} (V : UFrame J) (h : J → M) : S.Reel (T.theme J)
  day {J} (V : UFrame J) (h : J → M) (W : J → ℝ) :
    Coinage x V (fun j => z (W j))

namespace Hitch

variable {M : Type*} {x : Year K S} {z : ℝ → Year K T}
variable (r : Hitch M x z)
variable {I J : Type} {U : UFrame I} {V : UFrame J}

@[instance_reducible]
def coil (V : UFrame J) (h : J → M) (W : J → ℝ) :
    Coil x V (fun j => z (W j)) :=
  ⟨r.reel V h,r.day V h W⟩

@[instance_reducible]
def cable (b : U.Branch V) (h : J → M) :
    (S.theme I).Cable (T.theme J) :=
  fun i => r.reel (b.over i) h

@[instance_reducible]
def shift (b : U.Branch V) (h : J → M) (W : J → ℝ) :
    Shift (fun _ => x) b (fun j => z (W j)) :=
  ⟨fun i => r.coil (b.over i) h W⟩

lemma shift_cable (b : U.Branch V) (h : J → M) (W : J → ℝ) :
    (r.shift b h W).cable = r.cable b h :=
  rfl

end Hitch
end OAI.NumberTheory.Langlands.LatticeModifications.Rush
