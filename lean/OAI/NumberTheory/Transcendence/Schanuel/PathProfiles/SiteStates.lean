module

public import OAI.NumberTheory.Transcendence.Schanuel.PathProfiles.Calibration
public import OAI.NumberTheory.Transcendence.Schanuel.PathProfiles.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.Specialization.Scale
public import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Measurement
public import OAI.NumberTheory.Transcendence.Schanuel.Calibration.Realization
public import OAI.NumberTheory.Transcendence.Schanuel.Broadcast.Record
public import OAI.NumberTheory.Transcendence.Schanuel.ThermalSystem.Calibration

/-!
# Families of measured states

The states are indexed by a site and a reference site. Their recorded values must
satisfy the calibration conditions uniformly along convergent families of sites.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.PathProfiles

open Circuit CAT Presentation Calibration Pairing Swap Leakage Growth Holonomy PathTransport MovingFlags Specialization
open Filter Topology
open scoped PathTransport.Speed Alphabet

variable {p : Plan}

abbrev ticker (d : ℕ) (ι : Type) (B : ℕ → ℕ) (n : ℕ) := ComplexDigits (B n) (Ix d ι)

/-- StateSpace states, parameterized by site and reference site. -/
abbrev SiteStates (f : SelectedScales p) (A : f.I → p.P → StateSpace) (P : Pole) (d : ℕ) (ι : Type)
    [Fintype ι] [DecidableEq ι] (B : ℕ → ℕ) :=
  ∀ i s, Holonomy.Site P ι → Holonomy.Site P ι → A i s (ticker d ι B (f.n i))

section
variable {f : SelectedScales p} {E : StateFamily f}
  {Br : f.I → p.P → Broadcast} {A : f.I → p.P → StateSpace}
variable {P : Pole} {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {B : ℕ → ℕ}

def SiteStates.card [Recenter.Laws] (X : SiteStates f A P d ι B) (T : Relay f E Br A) :
    SiteReadout f E P d ι B :=
  fun i s t r => run (p.readout (ticker d ι B) _) ((T i s).record (X i s t r))

variable {N R : ℕ} {η : ℝ} {S : LogScale f.V}

/-- Capped; represents the measurement of the day profile along
any (macro-)convergent family of sites. -/
structure SiteStates.Valid [StateSpace.Facts] (X : SiteStates f A P d ι (band p R))
    (F : ∀ s, Measurement ((f.venue A).batch s) (ramp f) S N R η) : Prop where
  cap (i s t r) : StateSpace.Caps 0 1 (X i s t r)
  represents (s) {t : f.I → Holonomy.Site P ι} {r} (ht : Tendsto t f.V (𝓝 r)) :
    StateFamily.Represents (fun i => X i s (t i) r) ((F s).x (day f.V d t))

end

class Synchronization : Prop where
  synchronize {P : Pole} (d : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
      {p : Plan} {f : SelectedScales p} {E : StateFamily f}
      {Br : f.I → p.P → Broadcast} {A : f.I → p.P → StateSpace}
      [StateSpace.Facts] [Recenter.Laws] [∀ i s, (E i s).Kit]
      (T : Relay f E Br A)
      {N R : ℕ} {η : ℝ} {S : LogScale f.V}
      (F : ∀ s, Measurement ((f.venue A).batch s) (ramp f) S N R η)
      (bound : ∀ j : Ix d ι, deg j ≤ N) :
    ∃ X : SiteStates f A P d ι (band p R), X.Valid F ∧
      ∃ L, Contract (fun i s => (E i s).pal) L (X.card T)

end OAI.NumberTheory.Transcendence.Schanuel.PathProfiles
