module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Theorem
public import OAI.NumberTheory.Transcendence.MixedTate.Period
public import OAI.NumberTheory.Transcendence.MixedTate.OneKummer
public import OAI.NumberTheory.Transcendence.MixedTate.OneGeometric
public import OAI.NumberTheory.Transcendence.MixedTate.TateShort
public import OAI.NumberTheory.Transcendence.Exponential.Headline
import OAI.NumberTheory.Transcendence.MixedTate.TMatrix.Solvable
import OAI.NumberTheory.Transcendence.Shared.PrimeLogs
import OAI.NumberTheory.Transcendence.Shared.TatePi
import OAI.NumberTheory.Transcendence.Fields.Core

/-! # Joint independence: part without elliptic periods -/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate

open Groups MumfordTate Hoffman

lemma tateShapedField_le_solField (p : RSys.Pred qbar HT) :
    tateShapedField p ≤ solField p := by
  refine RSys.Pred.periodField_mono ?_
  rintro _ _ _ _ ⟨hx,P,rfl⟩
  exact ⟨hx,P.solvable_mt⟩

lemma logField_le_FT (l : MTLogs) : logField ≤ FT :=
  logField_le.mpr fun _ h => RSys.Pred.mem_periodField (p := @IsMixedTate) (l h) 0 1

lemma PeriodMZV.zeta (h : PeriodMZV) (s : MZVSeries) {n : ℕ} (hn : 2 ≤ n) :
    riemannZeta n ∈ RT := by
  rw [← s.2.2 n hn]
  exact h _ (by simp [Admissible]; omega)

namespace Elliptic

private lemma base_logField (a : Unit ⊕ Nat.Primes) : baseValues (.inl a) ∈ logField := by
  cases a with
  | inl => exact (tatePeriod_mem_iff_pi _).mp (mem_logField (by simp))
  | inr p => exact mem_logField (primeLog_mem_logSpace p)

theorem baseValues_independent [OneKummerTheory] (p : Exponential.PiAndPrimeLogs) (z : MZVOverOne) :
    AlgebraicIndependent qbar baseValues := by
  rw [baseValues, IntermediateField.ai_sum_iff]
  refine ⟨?_, (MZVOver.odd z).mono_base (IntermediateField.adjoin_le_iff.mpr ?_)⟩
  · unfold Exponential.PiAndPrimeLogs at p
    let f : Unit ⊕ Nat.Primes → Option Nat.Primes := Sum.elim (fun _ => none) some
    convert! p.comp f (by rintro (_|_) (_|_) <;> simp [f]) using 1
    funext a
    cases a <;> rfl
  · rintro _ ⟨a,rfl⟩
    exact logField_le_F1 (base_logField a)

theorem CombinedInput.assemblyStep [OneKummerTheory] (p : Exponential.PiAndPrimeLogs)
    (z : MZVOverOne) (l : MTLogs) (m : PeriodMZV) (s : MZVSeries)
    (t : TateShort) (g : OneGeometric) [GeometricGeneric] :
    CombinedInput where
  independent := baseValues_independent p z
  mem := by
    rintro (a|n)
    · exact logField_le_FT l (base_logField a)
    · apply RSys.Pred.periodRing_le_periodField
      simpa [baseValues] using m.zeta s (n := 2*n+3) (by omega)
  exists_generic := ⟨_,geometric_generic.toIsGeneric, g, le_trans t (tateShapedField_le_solField _)⟩

end Elliptic
end OAI.NumberTheory.Transcendence.MixedTate
