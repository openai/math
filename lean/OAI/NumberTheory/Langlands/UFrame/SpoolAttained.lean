module

public import OAI.NumberTheory.Langlands.UFrame.Spool
public import OAI.NumberTheory.Langlands.Low.Attainment
import OAI.NumberTheory.Langlands.TensorSbBasic

/-! Attainment in spooled windows by transfer of replica estimates. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.UFrame

open CategoryTheory.Langlands

open MeasureTheory Filter WindowWitness
open scoped Ac

variable {I : Type} {U : UFrame I} [Serre.Available.{0}]

private theorem sub_tens {C : I → Ac.{0}} [∀ i, Abel (C i)]
    [∀ i, SemTensor (C i)] [∀ i, TensorRightExact (C i)] (P : ULPlan U C)
    [P.full.MulClosed] [P.Monoidal]
    (X Y : P.cat) (s : ∀ i, Sb (X.rep i)) (t : ∀ i, Sb (Y.rep i)) :
    P.sub (X ⊗ₒ Y) (fun i => (s i).tensor (t i)) =
      (P.sub X s).tensor (P.sub Y t) := by
  let S := P.rawSub X s
  let T := P.rawSub Y t
  refine (P.sub_eq _ (S.tensor T) ?_).trans ?_
  · intro i
    rw [← P.eval_rawSub X s, ← P.eval_rawSub Y t]
    exact ((P.evalST i).sub_tensor (P.eval_exact i).rightExact S T).trans (Mor.aid_push _)
  exact (P.qST.sub_tensor P.q_exact.rightExact S T).trans (Mor.aid_push _)

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
variable [SemTensor C] [TailTensor C]
variable {K : Ac.{0}} [Tensor K] [LocalLimitsKit.{0,0}]

private theorem transfer (e : Eval C) (S : SpoolData K) (F : TFun K (FB C))
    (h : ∀ X, evlen e (win 1 (F X)) = S.mass X) {d}
    (w : ∀ X Y, 0 < S.mass Y → Holds F d (evlen e) X Y (S.mass Y))
    (X Y : U.spool (fun _ => S)) (hy : 0 < (U.spoolMass (fun _ => S)).mass Y) :
    Holds (U.lowSpool e S F h) d (len (U.evalLimit e)) X Y
      ((U.spoolMass (fun _ => S)).mass Y) := by
  let L := U.spool (fun _ => S)
  let G := U.lowSpool e S F h
  let R := U.repeating (Measure.dirac e)
  let P := R.plan
  have tr : P.Transfers (fun _ => evlen e) (len _) := by
    intro A
    apply (R.transfers A).congr
    intro i
    change (∫ z, _ ∂Measure.dirac e) = _
    rw [integral_dirac]
    exact div_one _
  let W (A : L) : P.cat := win d (G A)
  let sub {A : L} (s : ∀ i, Sb (win d (F (A.1 i)))) := P.sub (W A) s
  have ac {A B : L} (f : Mor A B) (s) :
      act G d f (sub s) =
        sub (fun i => act F d ((U.spoolEval _ i).map f) (s i)) := by
    exact (P.sub_push (W A) (W B) _ _).symm
  have cy {A : L} (s) :
      cyl G d Y (sub (A := A) s) =
        sub (fun i => cyl F d (Y.1 i) (s i)) := by
    unfold cyl sub
    rw [← P.sub_top (W Y), ← sub_tens]
    exact (P.sub_push _ _ _ _).symm
  intro p
  obtain ⟨p,rfl⟩ := P.sub_surjective (W (X ⊗ₒ Y)) p
  choose! x hx using fun i hi => w (X.1 i) (Y.1 i) hi (p i)
  use sub x
  change (len _).sbDist (cyl G d Y (sub x)) (sub p) * _ ≤
    2 * (len _).sbDist (twin G d (sub p)) (WindowWitness.flip G d (sub p))
  rw [WindowWitness.flip, twin, cy, cy, ac, ac]
  have lm := U.tendsto_spoolMass (fun _ => S) Y
  refine le_of_tendsto_of_tendsto ((tr.sbDist _ _ _).mul lm) ((tr.sbDist _ _ _).const_mul 2) ?_
  exact (lm.eventually (lt_mem_nhds hy)).mono fun i hi => hx i hi

public theorem lowSpool_port_attained
    (e : Eval C) [Subsingleton (Eval (U.evalLimit e))] [LengthComplete (U.evalLimit e)]
    (S : SpoolData K) (F : TFun K (FB C))
    (h : ∀ X, evlen e (win 1 (F X)) = S.mass X) {d} (hd : 0 < d)
    (w : ∀ X Y, 0 < S.mass Y → Holds F d (evlen e) X Y (S.mass Y)) :
    (Low.port (U.lowSpool e S F h) hd).sys.Attained := by
  apply Low.port_attained
  intro X Y
  have r : Low.rank (U.lowSpool e S F h) Y = _ := U.len_lowSpool e S F h Y
  rw [r]
  exact transfer e S F h w X Y

end OAI.NumberTheory.Langlands.UFrame
