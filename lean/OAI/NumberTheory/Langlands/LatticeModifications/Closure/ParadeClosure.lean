module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Citrus
public import OAI.NumberTheory.Langlands.LatticeModifications.Fanfare
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Wellspring
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.RadiantClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Trumpet
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.MintClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.CitrusClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.SewingClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.PianoClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Reservoir

/-!
# The basin parade

-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Closure

open Wall Filter
open scoped AG.Concrete Concrete

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}

theorem parade (l : S.Scope p) :
    ∀ᶠ r in Reservoir.wellspring.full, r.citrus.Parade l := by
  have := mintRaw l
  have := haveLocale
  filter_upwards [Reservoir.wellspring.fits, radiant, resounding] with r hr ha he
  exact ⟨Census.fanfare r.flowsInto_citrus he (sewing r), citrus_basic r hr.toFlows, ha⟩

theorem exists_parade (l : S.Scope p) : ∃ c : Census, c.Parade l := by
  have := Reservoir.wellspring_neBot
  obtain ⟨r,h⟩ := (parade l).exists
  exact ⟨_,h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Closure
