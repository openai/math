module

public import OAI.NumberTheory.Langlands.CrisChangeAPI
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.ArithmeticGeometry.Langlands.FF.Canonical.Closure
public import OAI.NumberTheory.Langlands.IndAPI
public import OAI.NumberTheory.Langlands.ExteriorAPI
public import OAI.NumberTheory.Langlands.CoinvAPI
public import OAI.NumberTheory.Langlands.CrisAPI
public import OAI.NumberTheory.Langlands.RawAPI
public import OAI.NumberTheory.Langlands.SplitAPI
public import OAI.NumberTheory.Langlands.IntegralAPI
import OAI.NumberTheory.Langlands.LocalWD.Canonical.IndCertification
import OAI.NumberTheory.Langlands.LocalWD.IntegralCertification
import OAI.NumberTheory.Langlands.LocalWD.Canonical.PlusCertification
import OAI.NumberTheory.Langlands.Period.Canonical.HTClosure
import OAI.NumberTheory.Langlands.Period.MonodromyClosure
import OAI.ArithmeticGeometry.Langlands.Geo.Canonical.Closure
import OAI.NumberTheory.Langlands.FRep.Geom
import OAI.NumberTheory.Langlands.FRep.LocalFrob

public section

open scoped OAI.ArithmeticGeometry.Langlands.FF.Canonical OAI.NumberTheory.Langlands.Period.Canonical
open scoped OAI.ArithmeticGeometry.Langlands.Geo.Canonical

namespace OAI.NumberTheory.Langlands.LocalWD.Canonical

open ArithmeticGeometry.Langlands

open Local

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (p : ℕ) [Fact p.Prime]

theorem fontaine (h : (resChar K).val = p) :
    ∃ hr : P.Rigid (pClosure K p h), Nonempty
      ((P.comparison _ hr).Compatible (extract K p) FRep.LocalGeometric) := by
  exact certify_fontaine h

theorem deligne (h : (resChar K).val ≠ p) :
    (∃ hc : Away.IsParameter (Away.parameter (tower K p)), Nonempty
      ((Away.comparison hc (LocalWeil.toGalois K).toMonoidHom).Compatible
        (extract K p) (fun X => X.IsContinuous))) ∧
    (∀ (X : FRep (QpBar p) (AbsGal K)), X.IsContinuous →
      ∀ s : KummerSystem K p, ‖s.x‖ < 1 →
        Away.Realizes (Away.parameter s)
          (X.comp (LocalWeil.toGalois K).toMonoidHom) X.localWD) := by
  exact certify_deligne h

variable {K p}

theorem semistableChosen {X : FRep (QpBar p) (AbsGal K)}
    {j : ClosureHom ℚ_[p] K} (hj : Isometry j.base) (hX : X.LocalGeometric)
    (σ : LocalWeil K) (hσ : 0 < WeilDegree.deg σ) :
    ∃ H : OpenSubgroup (AbsGal K), LocalWeil.toGalois K σ ∈ H ∧
      ∀ H' : Subgroup (AbsGal K), H' ≤ H.toSubgroup →
        (X.comp H'.subtype).StAdmissible (j.galMap.toMonoidHom.comp H'.subtype) := by
  exact getChosen hj hX σ hσ

end OAI.NumberTheory.Langlands.LocalWD.Canonical

namespace OAI.NumberTheory.Langlands.LocalWD.Canonical

scoped instance theory : LocalWDTheory := by
  exact getTheory

scoped instance ind : LocalWDIndAPI := by
  let : IndFrobAPI := FRep.indFrobAPI
  let : IndGeomAPI := FRep.indGeomAPI
  exact getInd

scoped instance exterior : LocalWDExteriorAPI := by
  exact getExterior

scoped instance coinv : LocalWDCoinvAPI := by
  exact getCoinv

scoped instance transport : LocalWDChangeAPI := by
  exact getChange

scoped instance crystalline : LocalWDCrisAPI := by
  exact getCris

scoped instance raw : LocalWDRawAPI := by
  exact getRaw

scoped instance splitFrame [PeriodRealization] : SplitFrameAPI := by
  exact getSplit

scoped instance integral : LocalWDIntegralAPI := by
  exact getIntegral

end OAI.NumberTheory.Langlands.LocalWD.Canonical
