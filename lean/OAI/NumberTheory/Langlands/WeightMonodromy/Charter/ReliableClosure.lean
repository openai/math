module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Reliable
public import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Foundation
public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
import OAI.NumberTheory.Langlands.LocalWD.Canonical.TheoryClosure
import OAI.ArithmeticGeometry.Langlands.Geo.Canonical.Closure
import OAI.NumberTheory.Langlands.Period.Canonical.HTClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Build.ConcreteClosure

/-! # Charter: reliability of our concrete library -/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Charter

set_option autoImplicit false

open scoped Period.Canonical LocalWD.Canonical
open scoped ArithmeticGeometry.Langlands.Geo.Canonical

public theorem reliable (p : ℕ) [Fact p.Prime] : Reliable (library p) := by
  exact ⟨background, _, Build.standard p, fun _ _ _ => ⟨basics, Build.sound p⟩⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Charter
