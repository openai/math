module

public import OAI.NumberTheory.Langlands.Roll.Records
public import OAI.NumberTheory.Langlands.EulerData.AtomSpectrum
public import OAI.NumberTheory.Langlands.UnitaryDefs
public import OAI.NumberTheory.Langlands.UOpsDual
public import OAI.Analysis.Langlands.Age.Atoms
public import OAI.NumberTheory.Langlands.Param.RatEuler

/-!
# Energy package with arithmetic frequency law
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands
open GlobalLanglandsGroup

namespace UDual
variable {K : Type} [Group K] [TopologicalSpace K]

open Classical in
/-- Pole multiplicity for a compact simple. -/
def poleNum (X : UDual K) : ℕ := if X = 1 then 1 else 0

@[simp] lemma poleNum_one : (1 : UDual K).poleNum = 1 := by simp [poleNum]
lemma poleNum_zero {X : UDual K} (hx : X ≠ 1) : X.poleNum = 0 := by simp [poleNum,hx]

end UDual

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]

/-- Cost identity for all modes (Euler data of the dual). -/
def Roll.Live (S : Roll K) : Prop :=
  ∀ q, ∃ Z, (S.score q).Atoms Z ∧
    ∀ X : UDual q.G, (X.dual.toParam.comp q.proj).ratEuler.AtomSpectrum (Z X) X.poleNum

variable (K) [Stabilizers K]

/-- Input for uses of energies in arithmetic. -/
class Roll.Input : Prop where
  exists_ready : ∃ S : Roll K, S.Ready
  live {S : Roll K} : S.Records → S.Live

end OAI.NumberTheory.Langlands
