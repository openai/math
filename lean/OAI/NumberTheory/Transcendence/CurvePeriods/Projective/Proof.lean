module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Projective.Spec
public import OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Spec
public import OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Spec
public import OAI.NumberTheory.Transcendence.CurvePeriods.Loop.Arc
public import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Results
import OAI.NumberTheory.Transcendence.CurvePeriods.Armory.Assembly
import OAI.NumberTheory.Transcendence.CurvePeriods.Projective.Descent
import OAI.NumberTheory.Transcendence.Curves.PeriodBasic

/-!
# Subspace theorem for curve periods

Proof of thm:projective by assembling the following inputs.

* Curves supply comparison matrices generating the period field after
  sufficient base extension, equipped with associated arc data
  (`ArcPrimitivesGenerate`).
* Arc data yield loop gates (`ArcLeGate`).
* Swap/bridge/boost/etc., in the form `GateKeyFromArm`, give the key obstruction.
* Geometry and key reduction yield convergence for Betti systems - directly
  in the trivial case, with an algebraic proxy in the general case.
* Frame transfer gives the joint subspace property from this convergence.

We first apply these last two steps just in the trivial case, giving the
algebraic proxy via the polygon theorem. We then apply them unrestricted.
Finally we descend from large number fields using the coefficient coverage.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith Descent NumberField

namespace ArmClass

variable (P : ArmClass) {K : Type} [Field K] [NumberField K] (i : RootI K)

lemma joint [GeometryResults] [Reduction]
    (frame : FrameTransfer) (h : KeyFromArm P) (S : Marks K) :
    JointSubspace S ((P.family i).coeff i S) := by
  -- Trivial comparisons also belong to this family.
  have htr : (CmpFamily.trivial K).Converges i S := by
    intro n _ _ c hc
    rw [(CmpFamily.trivial_mem c).mp hc]
    exact Reduction.trivial i S (fun _ _ _ => family_key h (P.family i).one) n
  have joint0 : JointSubspace S ⊥ := by
    intro d _ hd M hli hM
    exact frame i _ S htr d hd M hli
      (fun v k l => (bot_le : (⊥ : LocalCoeff S) ≤ (CmpFamily.trivial K).coeff i S) v (hM v k l))
  obtain ⟨f,g⟩ := GeometryResults.polygon.equivs (⊥ : LocalCoeff S)
  have proxy := g.mp (f.mp joint0)
  exact frame i _ S
    (Reduction.general i S (P.family i)
      (fun _ _ _ _ hc => family_key h hc) proxy)

def staged : Staged := fun _ i => (P.family i).field i

lemma of_entryField {n : Type} [Fintype n] {c : Comparison K n}
    (hc : (P.family i).mem c) {v : InfinitePlace K} {z : ℂ}
    (hz : z ∈ c.entryField i v) :
    (i.equiv v).symm z ∈ (P.family i).field i (.inf v) := by
  let E := (((P.family i).field i (.inf v)).restrictScalars ℚ).comap
    (i.equiv v).symm.toRingHom.toRatAlgHom
  suffices c.entryField i v ≤ E from this hz
  apply IntermediateField.adjoin_le_iff.mpr
  intro x hx
  change (i.equiv v).symm x ∈ (P.family i).field i (.inf v)
  rcases hx with ⟨y,rfl⟩ | ⟨j,k,rfl⟩
  · rw [← i.equiv_algebraMap, RingEquiv.symm_apply_apply]
    exact IntermediateField.algebraMap_mem ..
  · exact (P.family i).entry_mem i hc (.inf v) j k

lemma captured {z : ℂ} (hz : Generates P z) : z ∈ eventualField P.staged := by
  obtain ⟨k,hk,h⟩ := hz
  rw [mem_eventualField]
  filter_upwards [eventually_factors (algebraMap k ℂ)] with L hL i v
  obtain ⟨f,hf⟩ := hL (i.embedding v)
  obtain ⟨d,_,_,A,hA,hz⟩ := h L i v f hf
  exact P.of_entryField i (family_mem hA) hz

lemma captured_adjoin {z : ℂ} (hz : z ∈ IntermediateField.adjoin qbar {w | Generates P w}) :
    z ∈ eventualField P.staged := by
  let E := IntermediateField.extendScalars (qbar_le_eventualField P.staged)
  have : IntermediateField.adjoin qbar {w | Generates P w} ≤ E :=
    IntermediateField.adjoin_le_iff.mpr fun _ hw => P.captured hw
  exact this hz

end ArmClass

public theorem ProjectiveTheorem.assemblyStep
    (gen : ArcPrimitivesGenerate) (gate : Loop.ArcLeGate)
    (key : GateKeyFromArm) [GeometryResults] [Reduction] (frame : FrameTransfer) :
    ProjectiveTheorem := by
  have key' : KeyFromArm ArcPrimitives := KeyFromArm.mono gate key
  have h : PeriodComplex ≤ eventualField ArcPrimitives.staged :=
    fun _ hz => ArcPrimitives.captured_adjoin (gen hz)
  intro K _ _ S
  exact descent S _ h (fun _ => Curves.conj_mem_periodField)
    (fun _ i _ => ArcPrimitives.joint i frame key' _)

end OAI.NumberTheory.Transcendence.CurvePeriods
