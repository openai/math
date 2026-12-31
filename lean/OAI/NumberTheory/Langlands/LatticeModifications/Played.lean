module

public import OAI.NumberTheory.Langlands.Fr.Path
public import OAI.NumberTheory.Langlands.LatticeModifications.Period.Defs
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Limit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PhysicalModel

/-!
# Shell experiments

The state on an entropy label obtained by compressing a period and a
family of framed lattices at a given duration and message, as in
Paper 4 `shell:row`. The intermediate period bounds are hidden in the
definition because the result does not depend on them.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Matrix Period EN Digit Compression ArithmeticIntersections.Meters

namespace Traj

/-- Fixed environment for experiments with known bounds. -/
structure Env (p : Nat.Primes) (ι : Type) [Fintype ι] [DecidableEq ι] where
  Λ : Period ι
  g : GL ι ℚ_[p.val]
  b : GL ι ℚ_[p.val]

namespace Env

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι] (E : Env p ι)

/-- Intended when the local rational lattices are ordered. -/
def Ok : Prop := lat E.b ≤ lat E.g

abbrev Rel := Period.Rel E.g E.b

abbrev lab : ALab finiteKit := .ofFinite E.Rel

/-- Shell at the bounded digit. -/
abbrev Shell := DShell p E.Rel

/-- Shell geometry. -/
abbrev geom := physical p E.Rel

/-- Marking. -/
abbrev dest : Mark ι Unit E.lab := E.Λ.mark E.g E.b

/-- Target relative height, corresponding to covolume 1. -/
def base : ℝ := -(E.Λ.atP E.g).logVol

/-- Actual framed shell. -/
abbrev path (N : ℝ → Fr p ι) (t : ℝ) : E.Shell := Fr.path E.g E.b N t

variable {M : Lab finiteKit} {H : Geo finiteKit}
    (P : PhysicalModel p H) (z : Msg ι Unit M)

/-- Read a shell in the model. -/
abbrev read (x : E.Shell) : State H E.lab.lab := P.read E.lab x

/-- Compressed state in this environment, given any shell. -/
def run (t : ℝ) (x : E.Shell) : State H M :=
  compress z E.dest t (E.read P x)

lemma run_def (t : ℝ) (x : E.Shell) :
    E.run P z t x = compress z (E.Λ.mark E.g E.b) t (P.read E.lab x) := rfl

end Env
end Traj

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
  {M : Lab finiteKit} {H : Geo finiteKit}

/-- The compressed experiment. -/
def played (P : PhysicalModel p H) (z : Msg ι Unit M) (Λ : Period ι)
    (N : ℝ → Fr p ι) (t : ℝ) : State H M :=
  Classical.epsilon fun y => ∀ E : Traj.Env p ι, E.Λ = Λ → Fr.Bounds E.g E.b N t →
    y = E.run P z t (E.path N t)

end OAI.NumberTheory.Langlands.LatticeModifications
