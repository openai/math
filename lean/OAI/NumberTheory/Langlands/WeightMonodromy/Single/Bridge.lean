module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Single.Edge
public import OAI.NumberTheory.Langlands.WeightMonodromy.Single.String
import OAI.NumberTheory.Langlands.WeightMonodromy.Single.Dual
import OAI.NumberTheory.Langlands.FRep.TraceBasic
import OAI.NumberTheory.Langlands.FRep.OK
import OAI.NumberTheory.Langlands.FRep.Tate
import OAI.NumberTheory.Langlands.FRep.GlobalBasic
import OAI.NumberTheory.Langlands.Chevalley
import OAI.NumberTheory.Langlands.FRep.Continuous
import OAI.NumberTheory.Langlands.WD.Endpoints
import OAI.NumberTheory.Langlands.WD.Tensor
import OAI.NumberTheory.Langlands.WDTate

/-!
# Single-weight away purity and semisimplicity
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Single

open WeilDegree FRep Jordan

variable [PeriodRings] [GeoAPI] [IndFrobAPI] [LocalWDData] [LocalWDTheory]
  [EdgeJordan] [RecognitionTheorem] [ConstituentFieldTheorem]

public theorem conclude [WD.SquareCriterion] [WD.FssCriterion] : SingleAwayTheorem where
  away {F} _ _ {p} _ {X ι E w} hx hw b v hv := by
    have test {A B : FRep (QpBar p) (AbsGal F)} (a : A.TraceOK)
        (ba : A.IntegralBound ι E ((w : ℝ) / 2)) {D} (e : (A.wd v).Iso D)
        (b : B.TraceOK) (bb : B.IntegralBound ι E ((w : ℝ) / 2)) {D'} (f : (B.wd v).Iso D') :
        Bound (D.tensor D').coinv w := by
      have t : (A.tensor B).TraceOK :=
        ⟨a.1.tensor b.1,a.2.tensor b.2,a.3.tensor b.3⟩
      simpa only [add_halves] using (edge hv t (ba.tensor bb)).iso
        ((wd_tensor hv a b).trans (e.tensor f)).coinv
    have y := hx.dual.tate w
    have i : (X.dual.tate w).IntegralBound ι E ((w : ℝ) / 2) := by
      simpa using dual_tate hx hw (by simpa)
    have r := (wd_tate hv hx.dual w).trans ((wd_dual hv hx).tate w)
    have e := WD.Iso.refl (X.wd v)
    exact criterion X v w (test hx b e hx b e) (test y i r y i r) (test hx b e y i r)

end OAI.NumberTheory.Langlands.WeightMonodromy.Single
