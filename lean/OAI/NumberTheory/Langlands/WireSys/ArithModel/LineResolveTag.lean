module

public import OAI.NumberTheory.Langlands.WireSys.Emb.Factor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LineTag.LineOver
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LineSend
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.PullReform
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WrapperPairing
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.SegmentBasic

/-! Recognition of a line resolution from tags -/

namespace OAI.NumberTheory.Langlands.WireSys.ArithModel

open ArithmeticIntersections Arith
open scoped Ac

variable {ι : Type} {C : Ac.{0}} [Tensor C]

private theorem eval {R S : Arith} {F : TFun C R.B} {G : TFun C S.B}
    (m : BasedMap F G) {l : ι → R.UnitForm} {l' : ι → S.UnitForm}
    (hl : ∀ i, m.unitForm (l i) = l' i)
    (i : TI G.wgen (F.wgen.seq m.gT))
    (hi : ∀ X, m.giso X = (i.app X).symm)
    {Y : R.G} (p : LineTag ι F.wgen Y) :
    m.form (p.eval F l) = p.over G l' m.gT i := by
  have he := m.sendForm_line hl p.expr
  rw [BasedAddMap.sendForm, hi, Form.reframe_eq_iff_reframe_symm, IsoA.symm_symm] at he
  change (p.expr.ev G l').reframe (i.app _) = m.form (p.expr.ev F l) at he
  rw [LineTag.eval, m.form_reframe, ← he]
  rfl

variable {S : WireSys C} (M : S.ArithModel) (l : ι → M.R.UnitForm)

public theorem lineResolve_of_tag {R : Arith} (m : Map R M.R) (hc : m.CutExact)
    (F : TFun C R.G) (hF : F.SubquotDense)
    (e : S.Emb F.wireSys) (he : e.Surjective)
    (i : TI M.F.wgen (F.seq m.gT))
    (hi : ∀ ⦃X⦄ (p : S.pred X), (i.app X).inv.push (m.g.sub (e p)) = M.cut p)
    (tag : ∀ ⦃X⦄, LineTag ι F X → Form X)
    (ht : ∀ ⦃X⦄ (p : LineTag ι F X), m.form (tag p) = p.over M.F l m.gT i)
    (hs : ∀ ⦃Y⦄ (L : Form Y), ∃ (X : R.G) (p : LineTag ι F X), (tag p).Interval L) :
    ∃ H : M.LineResolution ι, H.LineValid l := by
  obtain ⟨D,hD⟩ := m.pull_reform hc F ((Reform.of M.F).pre i.symm) (fun X =>
    ⟨_, (ht (.ofExpr _ (.wire X))).trans (.trans (LineTag.over_ofExpr ..) rfl)⟩)
  induction F, D using Reform.induction with
  | _ B =>
    obtain ⟨k,hk⟩ := m.liftTI B M.F i.symm fun X =>
      (Form.reframe_eq_iff_reframe_symm _).mpr (hD X).symm
    let b := m.based k
    let l' : ι → R.UnitForm := fun j => tag (.line j)
    have hl (j : ι) : b.unitForm (l' j) = l j := by
      change (m.form (tag _)).reframe m.gT.unit.symm = _
      rw [ht, LineTag.over_line, ← Form.reframe_trans, IsoA.self_trans_symm, Form.reframe_refl]
    have hg : B.ExprGenerates l' := by
      refine ⟨hF,fun L => ?_⟩
      obtain ⟨_,p,h⟩ := hs L
      have eq : tag p = p.eval B l' :=
        hc.injective_form ((ht p).trans (eval b hl i hk p).symm)
      rw [eq] at h
      exact ⟨_,p.expr, (Form.interval_reframe _ p.iso).trans h⟩
    refine ⟨{ R := R, F := B, emb := e, realize := b, line := l' },
      he, hg, ?_, hl, hc⟩
    intro X p
    change (M.R.gen.iso (k.app X)).hom.push (m.g.sub (e p)) = _
    rw [hk]
    exact hi p

end OAI.NumberTheory.Langlands.WireSys.ArithModel
