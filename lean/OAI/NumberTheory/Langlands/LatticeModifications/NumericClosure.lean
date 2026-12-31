module

public import OAI.NumberTheory.Langlands.LatticeModifications.Euler.NumericProof
public import OAI.NumberTheory.Langlands.LatticeModifications.Euler.Reading.Divisors
public import OAI.NumberTheory.Langlands.LatticeModifications.Contrast

import OAI.NumberTheory.Langlands.LatticeModifications.ContrastProof
import OAI.NumberTheory.Langlands.AG.Grass.Closure
import OAI.NumberTheory.Langlands.AG.CohomologyClosure
import OAI.NumberTheory.Langlands.AG.HigherClosure
import OAI.NumberTheory.Langlands.AG.LengthClosure
import OAI.NumberTheory.Langlands.AG.PushClosure
import OAI.NumberTheory.Langlands.AG.PushScheme

/-! # Volume and contrast, numerical convention -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped AG.Concrete

theorem Euler.formulaTheorem (k : Type) [Field k] : Euler.Theorem k := by
  exact Euler.theorem_of_API k

theorem Contrast.contrastTheorem (k : Type) [Field k] : Contrast.Theorem k := by
  exact Contrast.contrast k


open AG Space _root_.CategoryTheory

theorem Euler.push_ok {k : Type} [Field k] :
    QcSepScheme (pt k) ∧
    (∀ {X : Space k}, Proper (toPt X) → QcSepScheme X) ∧
    ∀ {X Y : Space k} [QcSepScheme X] [QcSepScheme Y] (f : X ⟶ Y),
      Nonempty (QC.pull f ⊣ QC.push f) ∧ QC.IsHigher f (QC.rpush f) := by
  refine ⟨inferInstance, fun h => ?_, fun f =>
    ⟨⟨QC.pullPushAdj f⟩, (HigherAPI.hasHigher f).isHigher⟩⟩
  have := h.ftSep
  infer_instance

theorem Euler.Reading.certificate (k : Type) [Field k] : Euler.Reading.Certificate k := by
  exact Euler.Reading.certificate_mod

end OAI.NumberTheory.Langlands.LatticeModifications
