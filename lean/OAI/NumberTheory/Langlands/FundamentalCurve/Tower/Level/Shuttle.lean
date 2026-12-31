module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Loosen
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import OAI.NumberTheory.Langlands.Profile.Pull
import OAI.NumberTheory.Langlands.Profile.MeanOps
import OAI.NumberTheory.Langlands.HeckeLFunctions.Clip
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Compressing and approximating Loom
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections ED HeckeLFunctions Align
open scoped InnerProductSpace PTensor
open Filter

variable [Division] [HaveHeightSpectrum]
variable {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B} [T.Valid]
variable {q : LieQuotient T.K} {r : ℝ} {t : Tape B.P r} {l : t.Label q.G}

attribute [local instance low] InnerProductSpace.complexToReal

variable {L M : T.Level}
open Topology _root_.MeasureTheory

variable (h : L ≤ M)

@[expose] public def downLoom (h : L ≤ M) : M.Loom →L[ℝ] L.Loom :=
  PTensor.map (loft h).adjoint (loft h).adjoint

public lemma adjoint_loft (x) : (loft h).adjoint (loft h x) = x := by
  refine ext_inner_right ℝ fun y => ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  rfl

public lemma act_loft (q x) :
    M.harmonic.quat.act q (loft h x) = loft h (L.harmonic.quat.act q x) := by
  have j : M.harmonic.quat.J (loft h x) = loft h (L.harmonic.quat.J x) :=
    Subtype.ext ((M.fits_harmonic _).symm.trans (L.fits_harmonic x))
  cases q
  · rfl
  · rfl
  · exact j
  · rw [QuatStr.act_k,QuatStr.act_k,j]
    rfl

public lemma mean_loft (f : Profile L.K) (x) :
    (f.pull (projOfLE h)).mean M.heightRep (loft h x) =
      loft h (f.mean L.heightRep x) := by
  rw [Profile.mean_apply,Profile.mean_apply,← (loft h).integral_comp_comm (f.mean_integrable _ x)]
  have w := TimeGroup.kappa_preserving (projOfLE h) (projOfLE_surjective h)
  have k := (loft h).integrable_comp (f.mean_integrable L.heightRep x)
  rw [← w.map_eq] at k ⊢
  rw [integral_map w.measurable.aemeasurable k.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have e : M.heightRep.ρ z⁻¹ (loft h x) =
      loft h (L.heightRep.ρ (TimeGroup.map (projOfLE h) z)⁻¹ x) := by
    rw [← map_inv]
    exact Subtype.ext (T.heightSpectrum.intertwine h _ x (loft h x) rfl)
  simp only [map_smul,e]
  rfl

public lemma Pays.down {f : Profile L.K} {τ} (p : M.Pays τ (f.pull (projOfLE h))) :
    L.Pays (downLoom h τ) f := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [downLoom, crossProj_clip (act_loft h),p]
  simp only [neg_apply,smul_apply,ContinuousLinearMap.coe_restrictScalars',
    map_neg,map_smul]
  rw [mean_loft,adjoint_loft]

omit [Division] [HaveHeightSpectrum] in
private lemma gates {E I : Type} [NormedAddCommGroup E] (l : Filter I)
    (D : I → E → E) (d : ∀ i, LipschitzWith 1 (D i)) :
    IsClosed {x | Tendsto (fun i => D i x) l (𝓝 x)} :=
  (LipschitzWith.uniformEquicontinuous _ 1 d).equicontinuous.isClosed_setOfPred_tendsto continuous_id

omit [Division] [HaveHeightSpectrum] in
private lemma gatePair {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : F →L[ℝ] E) (B : E →L[ℝ] F)
    (a : ‖A‖ ≤ 1) (b : ‖B‖ ≤ 1) : LipschitzWith 1 (fun x => A (B x)) := by
  rw [← one_mul (1:NNReal)]
  exact (A.lipschitzWith.weaken (by exact_mod_cast a)).comp (B.lipschitzWith.weaken (by exact_mod_cast b))

local notation "H" q => loft (le_full (lie q))

public lemma tendsto_loft (x : T.harmonic) :
    Tendsto (fun q => (H q) ((H q).adjoint x)) atTop (𝓝 x) := by
  refine closure_minimal ?_
    (gates _ (fun q x => (H q) ((H q).adjoint x)) (fun q => ?_)) (T.heightSpectrum.dense x)
  swap
  · apply gatePair _ _ (norm_loft _)
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact norm_loft _
  · rintro x ⟨p,m⟩
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop p] with q pq
    let y : (lie q).harmonic := ⟨x.val,T.heightSpectrum.mono (show lie p ≤ lie q from pq) m⟩
    change (H q) y = (H q) ((H q).adjoint ((H q) y))
    rw [adjoint_loft]

public lemma norm_downLoom : ‖downLoom h‖ ≤ 1 := by
  apply (PTensor.norm_map_le ..).trans
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact (mul_self_le_mul_self (norm_nonneg _) (norm_loft h)).trans_eq (one_mul _)

public lemma tendsto_up_down (t : (full : T.Level).Loom) :
    Tendsto (fun q => upLoom (lie q).le_full (downLoom (lie q).le_full t)) atTop (𝓝 t) := by
  induction t using PTensor.induction_on with
  | closed =>
    exact gates _ _ fun q => gatePair _ _ (norm_upLoom (lie q).le_full) (norm_downLoom (lie q).le_full)
  | tmul x y =>
    simp_rw [downLoom,upLoom,PTensor.map_tmul]
    exact tendsto_pair (tendsto_loft x) (tendsto_loft y)
  | add a b i j =>
    simp_rw [map_add]
    exact i.add j
where
  tendsto_pair {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter I}
      {x y : I → E} {a b : E} (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) :
      Tendsto (fun i => x i ⊗πₜ[ℝ] y i) l (𝓝 (a ⊗πₜ[ℝ] b)) :=
    ((PTensor.tmul ℝ).continuous₂.tendsto _).comp (hx.prodMk_nhds hy)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
