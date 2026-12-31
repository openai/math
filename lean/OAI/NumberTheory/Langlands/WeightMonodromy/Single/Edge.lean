module

public import OAI.NumberTheory.Langlands.WeightMonodromy.JordanEdge
public import OAI.NumberTheory.Langlands.WeightMonodromy.Single.Bound
public import OAI.NumberTheory.Langlands.WeightMonodromy.Single.Local
public import OAI.NumberTheory.Langlands.TraceAPI
public import OAI.NumberTheory.Langlands.FrobAPI
public import OAI.NumberTheory.Langlands.GeoAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.Single.Multiplicity
import OAI.NumberTheory.Langlands.WD.EndOp
import OAI.NumberTheory.Langlands.TraceInduction
import OAI.NumberTheory.Langlands.FRep.TraceRestriction
import OAI.NumberTheory.Langlands.FRep.OK
import OAI.NumberTheory.Langlands.FRep.TraceBasic
import OAI.NumberTheory.Langlands.FRep.WDRes
import OAI.NumberTheory.Langlands.FRep.Frobenius
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.Jordan.Nullity
import OAI.NumberTheory.Langlands.FinPlace.Residue

/-!
# Induction extends edge estimate to general base and semisimple representations
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Single

open WeilDegree FRep Jordan

variable [PeriodRings] [LocalWDData] [LocalWDTheory]
  {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {X Y : FRep (QpBar p) (AbsGal F)} {v : FinPlace F} (hv : v.p.val ≠ p)

include hv

private theorem coinv_sum {A : FRep (QpBar p) (AbsGal F)} (e : A.SES X Y) (hx : X.TraceOK) :
    (X.wd v).coinv.Iso ((A.wd v).coinv.prod (Y.wd v).coinv) := by
  have ha := hx.of_subquotient e.isSubquotient_left
  have hy := hx.of_subquotient e.isSubquotient_right
  have i := wd_iso hv hx (ha.prod hy) (e.split hx.3)
  exact (i.trans (wd_prod hv ha hy)).coinv.trans (WD.coinv_prod ..)

private theorem coinv_embeds (e : Y.Embeds X) (hx : X.TraceOK) :
    (Y.wd v).coinv.Embeds (X.wd v).coinv := by
  obtain ⟨_,s⟩ := e.exists_ses
  exact (ses_prod ..).embeds.trans (coinv_sum hv s hx).symm.embeds

omit hv

variable [EdgeJordan]
  {ι : AlgClosure ℚ →+* QpBar p} {E : IntermediateField ℚ (AlgClosure ℚ)} {β : ℝ}

omit [PeriodRings] [LocalWDTheory] in
private theorem simple {X : FRep (QpBar p) (AbsGal ℚ)}
    (hx : X.TraceOK) (hs : X.Simple) (b : X.IntegralBound ι E β)
    (v : FinPlace ℚ) (hv : v.p.val ≠ p) : Bound (X.wd v).coinv β where
  roots g hg x h := by
    rw [LocalWeil.q_eq,v.resCard_comp]
    obtain ⟨a,b,-⟩ := EdgeJordan.edge hx hs b v hv g hg x h
    exact ⟨a,b⟩
  semi g hg x h := by
    rw [LocalWeil.q_eq,v.resCard_comp] at h
    by_cases r : x ∈ (X.wd v).coinv.roots g
    · exact semisimpleAt _ _ ((EdgeJordan.edge hx hs b v hv g hg x r).2.2 h)
    · exact semisimpleAt_of_notMem _ _ r

variable [RecognitionTheorem] [ConstituentFieldTheorem]

private theorem rational {X : FRep (QpBar p) (AbsGal ℚ)}
    (hx : X.TraceOK) (b : X.IntegralBound ι E β)
    (v : FinPlace ℚ) (hv : v.p.val ≠ p) : Bound (X.wd v).coinv β := by
  induction X using ses_induction generalizing E with
  | zero X hd =>
    exact .empty ((WD.dim_coinv_eq_zero _).mpr ((localGeo hv hx).localWD_dim.trans hd))
  | step A X Y e hs ih =>
    have ha := hx.of_subquotient e.isSubquotient_left
    have hy := hx.of_subquotient e.isSubquotient_right
    have r := RecognitionTheorem.arithmetic hx b.arithmeticBound
    obtain ⟨_,ba⟩ := ConstituentFieldTheorem.integralBound hx r e.isSubquotient_left
    obtain ⟨_,by'⟩ := ConstituentFieldTheorem.integralBound hx r e.isSubquotient_right
    exact ((simple ha hs ba v hv).prod (ih hy by')).iso (coinv_sum hv e hx).symm

include hv

public theorem edge [GeoAPI] [IndFrobAPI] (hx : X.TraceOK) (b : X.IntegralBound ι E β) :
    Bound (X.wd v).coinv β := by
  let f := ClosureHom.of (algebraMap ℚ F)
  let Y := X.galInd f
  have y : Y.TraceOK := hx.galInd f
  have z : (Y.galRes f).TraceOK := y.galRes f
  have e : X.Embeds (Y.galRes f) := X.embeds_ind_comp (f.injective_galMap f.finite)
  refine Bound.of_embeds (coinv_embeds hv e z) ?_
  have hv' : (v.restrict f.base).p.val ≠ p := by rwa [FinPlace.p_restrict]
  have t := wd_galRes f (localGeo hv' y) (w := v) rfl
  refine Bound.iso t.coinv.symm ?_
  rw [WD.coinv_comp]
  exact Bound.comp (rational y (b.galInd hx.2 f) _ hv') _ (LocalWeil.compatible_map ..)

end OAI.NumberTheory.Langlands.WeightMonodromy.Single
