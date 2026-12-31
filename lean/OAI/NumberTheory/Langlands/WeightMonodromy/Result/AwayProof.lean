module

public import OAI.NumberTheory.Langlands.WeightMonodromy.AwayTheorem
public import OAI.NumberTheory.Langlands.WeightMonodromy.Single
public import OAI.NumberTheory.Langlands.WeightMonodromy.Result.AwayActual
public import OAI.NumberTheory.Langlands.GeoAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.Result.Field
import OAI.NumberTheory.Langlands.GoodPrimeTrace
import OAI.NumberTheory.Langlands.FRep.GlobalAPI
import OAI.NumberTheory.Langlands.FRep.Range
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.WD.FssBasic
import OAI.NumberTheory.Langlands.WD.FssOps
import OAI.NumberTheory.Langlands.WD.PureOps

/-!
# The away theorem
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Result

open FRep WeilDegree LocalWeil

variable [PeriodRings] [LocalWDData] [LocalWDTheory]
  {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {X : FRep (QpBar p) (AbsGal F)}

variable [GoodPrimeTheorem] [SingleAwayTheorem]
  (hx : X.Geometric) (sx : X.Simple)

include hx sx

omit [GoodPrimeTheorem] [SingleAwayTheorem] [LocalWDTheory] [LocalWDData] in
theorem ok : X.TraceOK := ⟨hx.isContinuous,hx.finitelyRamified,sx.semisimple⟩

omit [LocalWDTheory] in
private theorem eff (he : X.Effective)
    (v : FinPlace F) (hv : v.p.val ≠ p) :
    ∃ w : ℕ, X.arithWeight = w ∧ SingleAwayProperties X v w := by
  have r := GoodPrimeTheorem.simple hx sx
  obtain ⟨w,hw⟩ := r.weight_nat he
  let ι := (ClosureHom.of (algebraMap ℚ ℚ_[p])).bar
  obtain ⟨E,b⟩ := r.integralBound he ι
  rw [hw] at b
  push_cast at b
  exact ⟨w,hw,SingleAwayTheorem.away (ok hx sx)
    (r.goodWeight (by simpa)) b v hv⟩

variable [GeoAPI]

private theorem all (v : FinPlace F) (hv : v.p.val ≠ p) :
    (X.wd v).Pure X.arithWeight ∧ (X.wd v).Fss := by
  obtain ⟨n,e⟩ := hx.exists_effective_tate
  obtain ⟨w,hw,p⟩ := eff (hx.tate n) (sx.twist _) e v hv
  have i := hx.wd_tate n v
  have pu := WD.pureFor_tate.mp (i.pureFor_iff.mp p.pure)
  rw [hx.arithWeight_tate sx.dim_pos.ne'] at hw
  have : (w : ℝ) - 2 * n = X.arithWeight := by
    exact_mod_cast (sub_eq_iff_eq_add.mpr hw.symm)

  rw [this] at pu
  exact ⟨pu,(WD.fss_tate_iff ..).mp (i.fss_iff.mp p.fss)⟩

private theorem props : AwayProperties X where
  field ι := by
    obtain ⟨E,hE,-,-,hf⟩ := field hx (GoodPrimeTheorem.simple hx sx)
      (fun v hv => (all hx sx v hv).1) ι
    exact ⟨E,hE,fun v hv => by rw [← hx.wd_roots_frob hv]; exact hf v hv.1 _ (deg_frob _)⟩
  weight v hv := weight_frob (ok hx sx) hv (all hx sx v hv.1).1
  integral he v hv := by
    obtain ⟨_,-,p⟩ := eff hx sx he v hv.1
    rw [← hx.wd_roots_frob hv]
    exact p.integral_wd _ (by simp)
  pure v hv := (all hx sx v hv).1
  fss v hv := (all hx sx v hv).2
  integral_wd he v hv := by
    obtain ⟨_,-,p⟩ := eff hx sx he v hv
    exact p.integral_wd

omit hx sx

theorem away : AwayTheorem where
  away hx sx := props hx sx

end OAI.NumberTheory.Langlands.WeightMonodromy.Result
