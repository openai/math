module

public import OAI.NumberTheory.Transcendence.MixedTate.Period
public import OAI.NumberTheory.Transcendence.MixedTate.OneKummer
public import OAI.NumberTheory.Transcendence.MixedTate.OneGeometric
public import OAI.NumberTheory.Transcendence.MixedTate.MT.API
public import OAI.NumberTheory.Transcendence.MixedTate.Joint.Full
public import OAI.NumberTheory.Transcendence.Exponential.Peak.One
public import OAI.NumberTheory.Transcendence.MixedTate.CurveType
public import OAI.NumberTheory.Transcendence.Arith.Diophantine.Transfer
import OAI.NumberTheory.Transcendence.Groups.Affine.Rational

/-!
# Joint theorem

We connect the abstract overlap and joint comparison arguments with the
1-motive and mixed Tate period fields. Then include the quantitative results
using bounds on the larger field of curve periods.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate

open Groups RSys MumfordTate Arith

def JointAmbient : Prop :=
  JointPackage HGeometric IsOneMotivic IsMixedTate

theorem JointAmbient.assemblyStep [GeometricGeneric] [OneKummerTheory]
    (g : OneGeometric) (s : ShortF1) (t : MTGeo) (k : MTKummer) (f : MTFrames) :
    JointAmbient :=
  ⟨geometric_generic, g, t, IsOneMotivic.tensorClosed, tensorClosed_isMixedTate,
   isOneMotivic_kummer, k, s, f⟩

theorem PeriodKummer.assemblyStep (h : JointAmbient) :
    PeriodKummer :=
  JointPackage.kummer h

theorem PeriodOverlap.assemblyStep (h : JointAmbient) :
    PeriodOverlap :=
  JointPackage.overlap h

section

variable [GenerationByKernel.{0}] [Goursat.{0}]

theorem JointCore.assemblyStep (h : JointAmbient) :
    JointCore := by
  intro _ _ _ _ _ _ _ _ ha ht hta htt
  exact (JointPackage.jointCase h ha ht hta htt).jointOnKummer

theorem FiniteOverlap.assemblyStep (h : JointAmbient) (e : Exponential.LogAI.{0}) :
    FiniteOverlap := by
  intro _ _ _ _ _ _ _ _ ha ht hta htt
  exact (JointPackage.jointCase h ha ht hta htt).joint e

end

theorem JointCurve.assemblyStep (a : OneMotivicCurvePeriods) (t : MTCurve) :
    JointCurve :=
  sup_le a t

theorem AlgebraicBounds.assemblyStep (j : JointCurve) (c : CurveType)
    [HybridTransfer] : AlgebraicBounds := by
  have t : LinearHybridDiophantineType jointField :=
    LinearHybridDiophantineType.mono c j
  have f := t.algebraicClosure.quasi
  exact ⟨fun _ _ z h => f _ z (fun i => mem_algebraicClosure_iff.mpr (h i)),
    fun z h => (f Unit (fun _ => z) (fun _ => mem_algebraicClosure_iff.mpr h)).univariate⟩

section

open Matrix MvPolynomial

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

lemma regular_jointTuple : Regular (jointTuple (n := n) (m := m)) := by
  unfold jointTuple
  apply regular_pi
  rintro (i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop

lemma equivariant_jointTuple : EquivariantOver qbar (jointTuple (n := n) (m := m)) := by
  intro σ hσ x
  funext i
  cases i <;> rfl

lemma jointMeasure (b : AlgebraicBounds)
    {A : HSys n} {T : HSys m} (ha : IsOneMotivic A) (ht : IsMixedTate T)
    (j : JointResult A T) :
    JointMeasure A T := by
  intro d
  have h (i) : jointTuple (A.P,T.P) i ∈ jointField := by
    cases i with
    | inl i =>
      exact (show F1 ≤ jointField from le_sup_left) (Pred.mem_periodField ha i.1 i.2)
    | inr i =>
      exact (show FT ≤ jointField from le_sup_right) (Pred.mem_periodField ht i.1 i.2)
  obtain ⟨C,hC,t⟩ := b.fixed _ (jointTuple (A.P,T.P))
    (fun i => isAlgebraic_algebraMap (⟨_,h i⟩ : jointField)) d
  refine ⟨C,hC, ?_⟩
  rintro f hf _ _ _ J hj ⟨x,hx,hne⟩
  apply t f hf
  rw [← (j.comparison hj).locus] at hx
  intro he
  exact hne ((regular_jointTuple.mv_aeval f).eq_zero_of_mem_zClosureOver
    (equivariant_jointTuple.mv_aeval f) (by simpa using he) hx)

end

theorem JointPeriodTheorem.assemblyStep (j : FiniteOverlap) (b : AlgebraicBounds) :
    JointPeriodTheorem := by
  intro _ _ _ _ _ _ _ _ ha ht hta htt
  have h := j ha ht hta htt
  exact ⟨h, jointMeasure b ha ht h⟩

end OAI.NumberTheory.Transcendence.MixedTate
