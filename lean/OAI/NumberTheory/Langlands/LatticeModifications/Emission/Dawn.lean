module

public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show
public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Scenery.Stamp
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Coinage
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bare
public import OAI.NumberTheory.Langlands.LatticeModifications.Replicate
public import OAI.NumberTheory.Langlands.LatticeModifications.Covers

/-!
# Bare station at years
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


namespace Emission

open Supply PIT Filter

variable {I : Type} {K : Ac.{0}} [Tensor K]
variable {S : Script} {T : Theme I}

namespace Year
variable (x : Year K S)

@[instance_reducible]
def scenery : S.Scenery where
  bench := x.bench
  gear := x.gear
  rolesSeed := x.rolesSeed
  rolesTest := x.rolesTest
  regionSeed := x.regionSeed
  regionTest := x.regionTest
  stampAux := x.stampAux

/-- Minting policy for bare sparks. -/
abbrev Buttons := ∀ m, ButtonPass (x.gear m)

/-- Sparks of rank one on step words, and literally stable policy
under inventory enlargement. -/
structure Stocks (p : x.Buttons) : Prop where
  stock (m : S.Record) : m.Sound → ∀ A ⊆ m.tray.kit.tokens, A.Steps → ∃ v, p m A v
  rank (m : S.Record) : m.Sound → ∀ A ⊆ m.tray.kit.tokens, ∀ v, p m A v → x.bench.rank v.carrier = 1
  covers (m n : S.Record) : m.Sound → n.Sound → n.Enlarges m →
    (x.gear m).Covers (x.gear n) m.tray.kit.tokens
  replicate (m n : S.Record) : m.Sound → n.Sound → n.Enlarges m →
    (p m).Replicates m.tray.kit.tokens (p n)

end Year

namespace Years

variable (x : Years K T)

abbrev scenery : T.Scenery := fun i => (x i).scenery
abbrev Buttons := ∀ i, (x i).Buttons

def Stocks (U : UFrame I) (p : x.Buttons) :=
  ∀ᶠ i in U.f, (x i).Stocks (p i)

variable (m : T.Records)

abbrev machine := x.scenery.machine m

abbrev lamp : Lamps (x.machine m) := fun i => (x i).lamp
abbrev viewer : Viewer (x.machine m) := ⟨x.lamp m,fun _ => ()⟩
abbrev wharf (U : UFrame I) (F : Face) := x.scenery.wharf m U F (.any _)
abbrev edict (U : UFrame I) (F : Face) := bare (x.wharf m U F) (x.viewer m)

end Years

section

variable [Serre.Available.{0}] {U : UFrame I}
variable {x : Year K S} {y : Years K T}

def Coinage.Replicates (c : Coinage x U y) (p : x.Buttons) (q : y.Buttons) :=
  ∀ m n h, (c.foot m n h).grade.Replicates
    m.tray.kit.tokens (p m) (fun i => q i (n i))

end

end Emission

end OAI.NumberTheory.Langlands.LatticeModifications
