module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.AlignUnary
public import OAI.NumberTheory.Langlands.WireSys.Sub.IsInclusion.Inclusion
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Unique
public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.PostIso

/-!
# Widening a horizontal row
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith ED
open scoped InnerProductSpace

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [Division]
variable {L M : T.Level} {d : Type} [Fintype d] {A : Diagram d L.H.B}
variable (hs : B.heightScalar.Valid)
variable {m : BasedMap (L.horiz false).F (M.horiz false).F}
include hs

public lemma wide_horizontal (ha : L.hScalar.Horizontal A) :
    M.hScalar.Horizontal (A.post m.bundleAF) :=
  (WireSys.Sub.based_similarity hs m).horiz ha

variable [Division.Laws] [PencilExtension.{0}] [ResolutionAPI false]
variable [B.R.Coherent] [BasedUniqueAPI]

public lemma wide_rowDefect (hm : L.D.sub.IsInclusion M.D.sub m)
    (ha : L.hScalar.Horizontal A) (x : d → GaussRat)
    {v : L.height} {w : M.height} (e : v.val = w.val) :
    M.rowDefect (A.post m.bundleAF) x w = L.rowDefect A x v := by
  have k := hm.hvec hs (L.D.sub.horiz_valid false (by simp))
    (M.D.sub.horiz_valid false (by simp)) ha (GaussRat.toComplex ∘ x)
  rw [L.D.sub.coe_hvec _ false ha, M.D.sub.coe_hvec _ false (wide_horizontal hs ha)] at k
  simp only [rowDefect,← e,show ‖w‖ = ‖v‖ from congrArg norm e.symm]
  erw [(WireSys.Sub.based_similarity hs m).gram_post ha,k]
  simp [realDiagram]

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
