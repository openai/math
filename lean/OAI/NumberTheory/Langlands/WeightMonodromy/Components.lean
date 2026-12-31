module

public import OAI.NumberTheory.Langlands.WeightMonodromy.PeriodBounds
public import OAI.NumberTheory.Langlands.WeightMonodromy.WeightMonodromy
public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
public import OAI.NumberTheory.Langlands.WeightMonodromy.GoodPrimeConsequences
public import OAI.NumberTheory.Langlands.WeightMonodromy.AwayTheorem
import OAI.NumberTheory.Langlands.WeightMonodromy.LocalAssembly
import OAI.NumberTheory.Langlands.WeightMonodromy.GoodProof
import OAI.ArithmeticGeometry.Langlands.Geo.Canonical.Closure
import OAI.NumberTheory.Langlands.Period.Canonical.HTClosure
import OAI.NumberTheory.Langlands.LocalWD.Canonical.TheoryClosure
import OAI.NumberTheory.Langlands.WD.PureOps
import OAI.NumberTheory.Langlands.WD.PureTheoryClosure
import OAI.NumberTheory.Langlands.WD.SquareCriterionClosure

/-!
# Components leading to Weight–monodromy

Closures conditional on the stated upstream separators.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open scoped ArithmeticGeometry.Langlands.FF.Canonical Period.Canonical LocalWD.Canonical

open scoped ArithmeticGeometry.Langlands.Geo.Canonical
attribute [local instance] WD.pureTheory WD.squareCriterion

private local instance helpers : Assembly.Helpers where
  ops D := {
    iso := fun e h => WD.PureFor.iso h e
    tate := fun h n => WD.PureFor.tate h n
    graded := fun h _ _ _ => WD.Pure.hasAllNorm h
    mem_iff := fun _ _ => D.mem_roots_iff_gr
    mem_tate := fun g x n => (D.r.mem_roots_tateWeil_iff n g x).mpr
  }

public theorem goodPrimeConsequences [GoodPrimeTheorem] : GoodPrimeConsequences := by
  exact derive_goodPrimeConsequences

public theorem awayConsequences [GoodPrimeTheorem] [AwayTheorem] :
    AwayConsequences := by
  exact derive_awayConsequences

public theorem coeffWeightMonodromy [GoodPrimeTheorem] [PeriodBounds] :
    CoeffWeightMonodromy := by
  exact derive_coeffWeightMonodromy

public theorem assemble_weightMonodromy [GoodPrimeTheorem] [AwayTheorem] [PeriodBounds] :
    GlobalWeightMonodromy := by
  have := coeffWeightMonodromy
  exact derive_weightMonodromy

end OAI.NumberTheory.Langlands.WeightMonodromy
