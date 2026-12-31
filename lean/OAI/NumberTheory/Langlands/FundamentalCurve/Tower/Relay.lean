module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Program
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio.Socket
public import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.Basic
import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio.Station
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.FormsClosureLanguage
import OAI.NumberTheory.Langlands.ED.Standard.ClosureMirror
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveScalarClosure.FieldAlg
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Tune

/-!
# Reception priors
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open Standard

variable {B : Base} [B.R.NeutralTensor] [B.Valid] (T : Tower B)
  [SecondCountableTopology T.K] [T.Valid]

open Forms Radio ED
open scoped ED.Standard Forms.Actual

variable [∀ L : T.Level, L.CompactLaws] [∀ L : T.Level, L.CoreScores]
    [T.ApertureRules] [T.Sized] [T.Fabric] [T.high.Table]

/-- Choose elliptic scalar parameters on a curve site; have a match on
any actual candidate it presents, and therefore a harmonic comparison
passing to the intrinsic recipe as in Radio.true_reading. -/
theorem relay {U L} (h : T.Recital U L)
    {k : Type} [Field k] (e : Sites.Retag k B.k) :
    Nonempty (Algebra K0 k) ∧
    ∀ [Algebra K0 k], ∃ α : Algebra K0 B.k, letI := α
      Nonempty (T.CastList U L) ∧ HaveOmega B.k ∧ PickUp e ∧
        Nonempty (Retune.Tune e false) := by
  refine ⟨⟨(e.equiv.symm.toRingHom.comp B.scalarHom).toAlgebra⟩,?_⟩
  intro β
  let : Algebra K0 B.k := (e.equiv.toRingHom.comp (algebraMap K0 k)).toAlgebra
  refine ⟨inferInstance,h.1,h.2,?_⟩
  have := Forms.haveComponent k
  have := Forms.haveComponent B.k
  have := Forms.haveOmega k
  have := h.2
  have := HaveScalarClosure.proved
  have := IsAlgClosed.of_ringEquiv _ k e.equiv.symm
  have t := Actual.tune_nonempty e
  rw [(Actual.changeSign_false _).mpr rfl] at t
  refine ⟨?_, t⟩
  intro _ _ q
  exact tune_pickUp t.some q

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
