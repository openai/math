module

public import OAI.NumberTheory.Langlands.WireSys.ArithModel.LineResolveTag
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PFSource.PFRealize
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Gen.GenMeasure

/-! The envelope on line tags -/

namespace OAI.NumberTheory.Langlands.WireSys.ArithModel

open ArithmeticIntersections Arith
open scoped Ac

variable {ι : Type} {C : Ac.{0}} [Tensor C] {S : WireSys C}
    (M : S.ArithModel) (l : ι → M.R.UnitForm)

public theorem lineResolve_of_gen [EnvelopeAPI] [LiftAPI]
    (g : Gen) (F : TFun C g.G) (hF : F.SubquotDense)
    (e : S.Emb F.wireSys) (he : e.Surjective)
    (j : TFun g.G M.R.G) (hj : j.Exact) (hr : ∀ X, M.R.rank (j X) = g.rank X)
    (i : TI M.F.wgen (F.seq j))
    (hi : ∀ ⦃X⦄ (p : S.pred X), (i.app X).inv.push (j.sub (e p)) = M.cut p) :
    ∃ H : M.LineResolution ι, H.LineValid l := by
  let P : PFSource j := {
    exactGen := hj
    rank := hr
    Sym := LineTag ι F
    nil := ⟨_, .wire _, F.zeroIso⟩
    unit := .unit
    plus := LineTag.bip
    tensor := LineTag.mul
    eval := LineTag.over M.F l j i
    eval_unit := LineTag.over_unit ..
    eval_plus := LineTag.over_bip _ _ _ _
    eval_tensor := LineTag.over_mul _ _ _ _
  }
  let E := P.proto.envelope
  obtain ⟨m,hc,ht⟩ := P.realize E
  exact M.lineResolve_of_tag l m.map hc F hF e he i hi (fun _ => E.form) ht
    (fun _ => E.interval)

end OAI.NumberTheory.Langlands.WireSys.ArithModel
