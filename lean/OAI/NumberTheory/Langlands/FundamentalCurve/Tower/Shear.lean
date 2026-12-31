module

public import OAI.NumberTheory.Langlands.PostIso
public import OAI.NumberTheory.Langlands.LevelHeight
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.Translate
public import OAI.NumberTheory.Langlands.FundamentalCurve.SourceAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.FullSampleBasic

/-!
# Interchanging widening and translation
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {L : T.Level}
open ED
variable [SecondCountableTopology T.K] [Division]
variable {d : Type} [Fintype d]
open WireSys

public class _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Marshal (T : Tower B) : Prop where
  law (L : T.Level) : L.D.TranslateLaw false

variable {M : T.Level} {m : BasedMap (L.horiz false).F (M.horiz false).F}
variable [B.Valid] [T.Valid] [ResolutionAPI false] [LevelSourceAPI] [BasedUniqueAPI]
variable [T.Marshal]

/-- As in ActionStep.iso_cross (here using TranslateLaw). -/
public theorem iso_widen_translate (e : L ≤ M) (hi : L.D.sub.IsInclusion M.D.sub m)
    (A : Diagram d L.H.B) (z : M.Z) :
    ((A.post m.bundleAF).post (M.D.translate false z).bundleAF).IsoOn
      ((A.post (L.D.translate false (TimeGroup.map (projOfLE e) z)).bundleAF).post m.bundleAF)
      Set.univ := by
  have h := Marshal.law L
  have k := Marshal.law M
  let y := TimeGroup.map (projOfLE e) z
  have lin : (L.D.translate false y).LinearDegree := ⟨_,h.affine y⟩
  apply Diagram.IsoOn.symm
  refine (A.iso_postSeq _ m.toBasedTMap).trans (Diagram.IsoOn.trans
    (Sub.iso_post (L.D.sub.horiz_valid false (by simp)) A (lin.seq m.linearDegree)
      (m.linearDegree.seq ⟨_,k.affine z⟩) ?_) (A.iso_postSeq ..).symm)
  intro X p
  rw [BasedTMap.seq_toBasedAddMap, BasedAddMap.seq_cut, BasedTMap.seq_toBasedAddMap,
    BasedAddMap.seq_cut, h.lifts, hi.cut, hi.cut, k.lifts]
  apply congrArg
  apply M.D.sub.incl.injective
  rw [← M.D.eval_incl]
  change L.D.sub.incl (L.D.action.act y p) = M.D.eval z (L.D.sub.incl p)
  rw [← L.D.eval_incl, eval_eq_act, eval_eq_act]
  exact sample_act_projOfLE e ((L.mem_iff_core _).mp (L.D.sub.incl_mem p)) z

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
