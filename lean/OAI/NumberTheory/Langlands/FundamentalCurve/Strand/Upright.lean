module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Shift
public import OAI.NumberTheory.Langlands.WireSys.Emb.Factor
import OAI.NumberTheory.Langlands.WireSys.ArithModel.Resolution.Realizes

/-! Horizontal cuts in full unary. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand
open ArithmeticIntersections Arith WireSys

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [B.Valid] [T.Valid]
  [TowerCompletionAPI] [ResolutionAPI false]
  (L : T.Level) {X : B.R.N}

def upright : (L.H.wireOver (L.horiz false).F).Emb T.D.sub.sys :=
  (Sub.inclusion L.quotient.sub_le).comp
    ((L.horiz false).emb.inv (horiz_valid L).full)

theorem upright_cut (p : L.D.sub.sys.pred X) :
    upright L ((L.horiz false).cut p) = Sub.inclusion L.quotient.sub_le p :=
  congrArg (Sub.inclusion L.quotient.sub_le).app ((L.horiz false).emb.inv_app _ p)

theorem upright_d (p : ((L.horiz false).F.bundle X).Cut) :
    ((L.horiz false).F.bundle X).d p = T.D.sub.arithModel.d (upright L p) := by
  obtain ⟨p,rfl⟩ := (horiz_valid L).full p
  rw [upright_cut]
  exact (horiz_valid L).realizes.d_eq p

theorem upright_level {M : T.Level} {i}
    (a : L.D.sub.IsInclusion (c := false) (c' := false) M.D.sub i)
    (p : ((L.horiz false).F.bundle X).Cut) :
    upright M (i.cut p) = upright L p := by
  obtain ⟨p,rfl⟩ := (horiz_valid L).full p
  erw [a.cut, upright_cut, upright_cut]
  rfl

theorem upright_act [Wind L] {z : T.Z} {v : L.Z}
    (h : TimeGroup.map L.proj z = v) (p : ((L.horiz false).F.bundle X).Cut) :
    T.D.action.act z (upright L p) = upright L ((gust v).cut p) := by
  subst v
  obtain ⟨p,rfl⟩ := (horiz_valid L).full p
  erw [upright_cut, (Wind.law (L := L)).lifts, upright_cut]
  apply T.D.sub.incl.injective
  rw [← T.D.eval_incl]
  exact (L.quotient.eval z (L.D.sub.incl_mem p)).trans (L.D.eval_incl _ p)
end OAI.NumberTheory.Langlands.FundamentalCurve.Strand
