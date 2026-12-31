module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.StageAward
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Glis
public import OAI.NumberTheory.Langlands.MotionSpectrum
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModesAPI
import OAI.NumberTheory.Langlands.Profile.MeanOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectralEnergy
import OAI.NumberTheory.Langlands.Profile.ZoomBasic

/-!
# Timbre of a slot
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
open ArithmeticIntersections ED HeckeLFunctions Align
open scoped InnerProductSpace PTensor
open Filter

variable [Division] [HaveHeightSpectrum]
variable {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B} [T.Valid]
variable {q : LieQuotient T.K} {r : ℝ} {t : Tape B.P r} {l : t.Label q.G}
open Schatten
attribute [local instance low] InnerProductSpace.complexToReal

/-- Hilbert–Schmidt lift of a slot. -/
@[expose] public def Timbre (L : T.Level) (f : Profile L.K)
    (M : HS ℝ L.harmonic L.harmonic) : Prop :=
  M.val = (f.mean L.heightRep).restrictScalars ℝ

namespace Timbre

variable {L : T.Level} {f g : Profile L.K} {M N : HS ℝ L.harmonic L.harmonic}

public lemma add (h : L.Timbre f M) (k : L.Timbre g N) : L.Timbre (f+g) (M+N) := by
  change M.val + N.val = _
  rw [h,k,Profile.mean_add]; rfl

public lemma commutes (h : L.Timbre f M) : L.harmonic.quat.Commutes M.val := by
  rw [h,QuatStr.commutes_iff]
  refine ⟨fun x => (map_smul (f.mean L.heightRep) _ _),fun x => ?_⟩
  let J := (L.harmonic.quat.act .j).toLinearIsometry.toContinuousLinearMap
  change f.mean _ (J x) = J (f.mean _ x)
  rw [Profile.mean_apply,Profile.mean_apply,← J.integral_comp_comm (f.mean_integrable _ x)]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [map_smul]
  exact congrArg _ (L.harmonic.commute _ x).symm

public lemma half {τ} (h : L.Timbre f M) (p : L.Pays τ f) :
    (2:ℝ)⁻¹ • M = -glis L.harmonic.quat τ := by
  suffices ((2:ℝ)⁻¹ • M.val = -(glis L.harmonic.quat τ).val) from
    StrongerNorm.Space.ext this
  rw [h,val_glis,p,neg_neg]

end Timbre

variable [HaveMotionSpectrum] [ModesTheory.{0}] [SetupPricesAPI]
variable (s : l.RunSetup (T.motion q))
include s

omit [HaveHeightSpectrum] in
private lemma eHs (f : Profile q.G) :
    eHsNorm ((f.mean (lie q).heightRep).restrictScalars ℝ) ^ 2 =
      4 * l.energy f.signal := by
  rw [s.prices.spectral.eq_spectralEnergy f.signal.isSignal f.signal.nonneg]
  exact ((Valid.level q).motionSpectrum true).energy f

public lemma has_timbre {f : Profile q.G} (hf : l.RegularLSC f) :
    ∃ M, (lie q).Timbre f M := by
  have h : IsHS ((f.mean (lie q).heightRep).restrictScalars ℝ) := by
    apply lt_top_iff_ne_top.mpr
    intro e
    have k := eHs s f
    rw [e, ENNReal.top_pow (by decide)] at k
    exact (ENNReal.mul_ne_top (by norm_num)
      ((s.prices.energy_ne_top _).mpr hf.1)) k.symm
  exact ⟨h.toHS,h.val_toHS⟩

public lemma Timbre.cost {f} {M} (h : (lie q).Timbre f M) (hf : l.RegularLSC f) :
    ‖M‖^2 = 4 * l.slotCost f := by
  have k := eHs s f
  rw [← h, HS.eHsNorm_val] at k
  rw [s.prices.cost hf.eligible]
  simpa using congrArg ENNReal.toReal k

omit [Division] [HaveHeightSpectrum] [HaveMotionSpectrum] [B.Valid] [T.Valid]
  [B.R.NeutralTensor] in
public lemma slotCost_right {f} (z : TimeGroup q.G)
    (h : l.RegularLSC f) (h' : l.RegularLSC (f.right z)) :
    l.slotCost (f.right z) = z.scale * l.slotCost f := by
  have e (g : Profile q.G) (hg : l.RegularLSC g) :=
    (s.prices.cost hg.eligible).trans (congrArg ENNReal.toReal
      (s.prices.spectral.eq_spectralEnergy g.signal.isSignal g.signal.nonneg))
  let c := Real.exp (1/2 * z.1.toAdd)
  have hc : 0 ≤ c := Real.exp_nonneg _
  have eq : (fun y => ((f.right z).signal y : ℂ)) =
      (c:ℂ) • (fun y => (f.signal (y*z⁻¹) : ℂ)) := by
    funext y
    simp [Profile.signal_right,c,(Real.exp_nonneg _)]
  rw [e _ h',e _ h,eq,spectralEnergy_smul,
    spectralEnergy_mul_right _ (F := fun y => (f.signal y : ℂ)) f.signal.integrable.ofReal,
    ENNReal.toReal_mul]
  congr 1
  simp only [ENNReal.toReal_pow,enorm_eq_nnnorm,ENNReal.coe_toReal,coe_nnnorm,
    Complex.norm_real,Real.norm_of_nonneg hc]
  rw [show c = Real.exp _ from rfl,← Real.exp_nat_mul,TimeGroup.scale]
  congr 1; push_cast; ring

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
