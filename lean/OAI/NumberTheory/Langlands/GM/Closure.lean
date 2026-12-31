module

public import OAI.NumberTheory.Langlands.GM.Family
public import OAI.NumberTheory.Langlands.GM.ConventionClosure
import OAI.NumberTheory.Langlands.GM.Proof
import OAI.NumberTheory.Langlands.GM.Transport
import OAI.NumberTheory.Langlands.GM.RationalProof
import OAI.NumberTheory.Langlands.GM.RootClosure
import OAI.NumberTheory.Langlands.LAG.CompactClosure
import OAI.NumberTheory.Langlands.CoefficientComparison
import OAI.ArithmeticGeometry.Langlands.Geo.Canonical.Closure
import OAI.NumberTheory.Langlands.Period.Canonical.HTClosure
import OAI.NumberTheory.Langlands.LocalWD.Canonical.TheoryClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.AwayFinal
import OAI.NumberTheory.Langlands.WeightMonodromy.ExactLocalCompatibility

/-!
# P7 prop:group-models
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GM

open scoped ArithmeticGeometry.Langlands.FF.Canonical Period.Canonical LocalWD.Canonical
open scoped ArithmeticGeometry.Langlands.Geo.Canonical
open FRep WeightMonodromy

public theorem certificate : CertificateTheorem := by
  have := LAG.compactAPI
  have := awayTheorem
  have := exactLocalCompatibility
  have : UniformModels := by
    constructor
    intro F _ _ p _ X i hg hs
    let a : TraceMember F := { p, X, ι := i, ok := ⟨hg.isContinuous,hg.finitelyRamified,hs⟩ }
    obtain ⟨E,e,c⟩ := ExactLocalCompatibility.main a hg
    refine ⟨E,e,?_⟩
    intro K _ _ f V hv v
    obtain ⟨D,h,_⟩ := c.model_label c.self f hv v
    exact ⟨D,h⟩
  apply certificateTheorem
  intro p _
  obtain ⟨e⟩ := exists_padic_complex_equiv p
  exact RationalAPI.transport (rational_complex rootDescent) e

variable {F : Type} [Field F] [NumberField F]

/-- Models inside the algebraic monodromy group.

`Family` gives models, at each place `P` gives rational representatives
in tensor coordinates, and `Family.simultaneous` for evaluation.
-/
public theorem groupModels (a : TraceMember F) (hg : a.X.Geometric) :
    ∃ b E, Family a b E ∧
      (∀ {L : Type} [Field L] [NumberField L] (f : ClosureHom F L) (w : FinPlace L),
        Models (E.toSubfield.map a.ι) (image (a.X.withTate.galRes f) b) ∧
        Nonempty (Place (a.X.withTate.galRes f) b w (canonical w.Comp a.p) (E.toSubfield.map a.ι))) := by
  have := exactLocalCompatibility
  obtain ⟨b,E,h⟩ := family_proof certificate a hg
  exact ⟨b,E,h,fun f w => h.cert.place f w _⟩

end OAI.NumberTheory.Langlands.GM
