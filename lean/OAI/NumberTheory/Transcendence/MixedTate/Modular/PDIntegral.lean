module

public import OAI.NumberTheory.Transcendence.MixedTate.Rankin.Formula
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.PDFundamental
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.PDCutoff
public import OAI.NumberTheory.Transcendence.MixedTate.Rankin.Growth
import OAI.NumberTheory.Transcendence.Geo.Analytic.ExtBasis

/-!
# Pairing by integral on a modular domain

Finishes the modular regulator bridge. Using earlier files:

* Obtain pairing of an open-curve form β with a cusp form f via
  Poincaré pairing and the relative cusp class. Cutoff lemma and
  dominated convergence show it is the integral of β ∧ τ f dz
  on a SiegelDomain (up to common rational normalization).
* Therefore `OpenProjection` assembled: arch-system projection
  via Poincaré duality plus relative quotient, and the exact
  regulator conclusion by calibration plus Rankin.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology Metric UpperHalfPlane
open scoped MatrixGroups

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.CurveModel

open MixedTate.Modular Analytic Form Rankin

variable {M : ℕ} (S : CurveModel M)

/-- Growth condition on a modular differential form. -/
def Moderate (β : Form (S.Y.pt Qc)) : Prop :=
  PolyBound (β.eval (S.u ∘ ofComplex))

private lemma norm_pull :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : Ext ℂ, v.HasDeg 1 → ∀ l : ℂ →L[ℝ] ℂ,
      ‖Ext.pull l v‖ ≤ C * ‖v‖ * ‖l‖ := by
  obtain ⟨g,hg⟩ := (Ext.ι (E := ℂ)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (fun _ _ => (Ext.ι_inj ..).mp))
  let L := (Ext.ι (E := ℂ)).toContinuousLinearMap
  let G := g.toContinuousLinearMap
  refine ⟨‖L‖ * ‖G‖, by positivity, fun v hv l => ?_⟩
  have e : Ext.ι (G v) = v := by
    obtain ⟨u,rfl⟩ := hv.exists_ι
    exact congrArg Ext.ι (DFunLike.congr_fun hg u)
  conv_lhs => rw [← e,Ext.pull_ι]
  rw [mul_assoc ‖L‖,mul_assoc ‖L‖]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((ContinuousLinearMap.opNorm_comp_le ..).trans
      (mul_le_mul_of_nonneg_right (G.le_opNorm v) (norm_nonneg _))) (norm_nonneg _))

open Function.Periodic ModularGroup Real

variable (γ : SL(2,ℤ))

private lemma q_compact :
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ ball 0 1 ∧ ∀ z ∈ fd, S.q γ z ∈ K := by
  have pos := S.width_posR γ
  refine ⟨_, isCompact_closedBall 0 (Real.exp (-π / S.width γ)),
    closedBall_subset_ball (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
      (neg_lt_zero.mpr pi_pos) pos)), fun z hz => ?_⟩
  have him : 1/2 ≤ z.im := by
    nlinarith [three_le_four_mul_im_sq_of_mem_fd hz,z.im_pos]
  rw [mem_closedBall, dist_zero_right,q,norm_qParam, Real.exp_le_exp]
  refine div_le_div_of_nonneg_right ?_ pos.le
  change -2 * π * z.im ≤ -π
  nlinarith [pi_pos]

private lemma q_decay {u : ℂ → ℝ} (h : PolyBound u) :
    ∃ B : ℝ, ∀ z ∈ fd, u ((γ • (z : ℍ)) : ℍ) * ‖S.q γ z‖ ≤ B := by
  let r : ℝ := 2 * π / S.width γ
  have hr : 0 < r := div_pos (by positivity) (S.width_posR _)
  obtain ⟨C,d,b⟩ := (h.comp_smul γ).bound_fd
  refine ⟨|C| * (d.factorial / r^d), fun z hz => ?_⟩
  have hu := b z hz
  rw [PolyBound.up_coe, Real.norm_eq_abs] at hu
  refine (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
    (hu.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg z.im_pos.le _))))
    (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [q,norm_qParam, show -2 * π * (z : ℂ).im / S.width γ = -(r * z.im) from
    show -2 * π * z.im / _ = _ by unfold r; ring, Real.exp_neg]
  have he := pow_div_factorial_le_exp (r * z.im) (mul_nonneg hr.le z.im_pos.le) d
  rw [mul_pow] at he
  field_simp at he ⊢
  linarith

private def factor (w : ℂ) : ℂ :=
  tau / ((S.width γ : ℝ) : ℂ) * denom (γ⁻¹ : SL(2,ℤ)) w ^ (-2 : ℤ)

private lemma change_disk (α : Form (S.X.pt Qc)) (z : ℍ) :
    let w : ℍ := γ • z
    ∃ l : ℂ →L[ℝ] ℂ,
      ‖l‖ = ‖factor S γ w‖ * ‖S.q γ z‖ ∧
      α.eval S.ubC w = Ext.pull l (α.eval (S.disk γ) (S.q γ z)) := by
  intro w
  let g (t : ℂ) := γ⁻¹ • ofComplex t
  let h := S.q γ ∘ g
  have hg : g w = z := by simp [g,w]
  have hc : SmoothAt h (w : ℂ) :=
    (S.qIso _ _).holAt.smoothAt.comp ((regAt_smul_SL _ _).comp (regAt_ofComplex w.im_pos))
  have hd : HasDerivAt (fun t => (g t : ℂ)) (denom (γ⁻¹ : SL(2,ℤ)) w ^ (-2 : ℤ)) w := by
    let A : GL (Fin 2) ℝ := (γ⁻¹ : SL(2,ℤ))
    have e : A.val.det = 1 :=
      (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ⁻¹).property
    have := (hasStrictDerivAt_smul (g := A) (by rw [e]; simp) w).hasDerivAt
    rw [e, Complex.ofReal_one, one_div] at this
    rw [zpow_neg, zpow_ofNat]
    exact this
  have hh := (derivQ (S.width γ) _).comp _ hd
  rw [hg, mul_assoc] at hh
  have dh : HasDerivAt h (S.q γ z * factor S γ w) w := hh
  refine ⟨fderiv ℝ h w, ?_, ?_⟩
  · rw [(dh.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv,
      ContinuousLinearMap.norm_restrictScalars, ← norm_deriv_eq_norm_fderiv,
      dh.deriv,norm_mul,mul_comm]
  · have hw : h w = S.q γ z := congrArg (S.q γ) hg
    have te : Tests ⊤ (S.disk γ) (h w) := by
      rw [hw]; exact Tests.top ((S.diskIso γ (S.q_mem γ z)).holAt.smoothAt)
    have e : S.disk γ ∘ h = S.ubC := by
      funext t
      dsimp only [h,g,ubC,Function.comp_apply]
      rw [disk_q',smul_inv_smul]
    rw [← e,α.eval_comp te hc,hw]

variable {f : Forms M} (A : S.Cutoff f)
  {β : Form (S.Y.pt Qc)} (hb : S.Moderate β)
include hb

private lemma bound_fd :
    ∃ B : ℝ, ∀ n, ∀ z ∈ fd, ‖S.density (β * S.onOpen (A.form n)) (γ • z)‖ ≤ B := by
  obtain ⟨C,pos,hC⟩ := norm_pull
  obtain ⟨K,hK,sub,k⟩ := q_compact S γ
  obtain ⟨D,d⟩ := A.bound γ K hK sub
  let L := (Ext.eval Complex.basisOneI).toContinuousLinearMap
  have hf : PolyBound (factor S γ) :=
    (PolyBound.const _).mul (PolyBound.denom_zpow γ⁻¹ (-2))
  obtain ⟨B,bd⟩ := q_decay S γ ((PolyBound.im.pow 2).mul ((PolyBound.const ‖L‖).mul
    ((PolyBound.norm hb).mul ((PolyBound.const (C * D)).mul hf.norm))))
  refine ⟨B, fun n z hz => ?_⟩
  let w : ℍ := γ • z
  have ha : ‖(A.form n).eval S.ubC w‖ ≤ C * D * ‖factor S γ w‖ * ‖S.q γ z‖ := by
    obtain ⟨l,hl,e⟩ := change_disk S γ (A.form n) z
    rw [e,mul_assoc, ← hl]
    exact (hC _ ((A.deg n).eval ..) _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (d n _ (k z hz)) pos) (norm_nonneg _))
  refine le_trans ?_ (bd z hz)
  rw [density,eval_mul,eval_onOpen,norm_smul,Real.norm_of_nonneg (sq_nonneg _),
    mul_assoc, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  refine (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left ha (norm_nonneg _))

open CongruenceSubgroup

variable (F : SiegelDomain (Gamma1 M))

private lemma bound_F :
    ∃ B : ℝ, ∀ n, ∀ z ∈ F.carrier, ‖S.density (β * S.onOpen (A.form n)) z‖ ≤ B := by
  obtain ⟨J,h⟩ := F.covered
  choose B b using fun γ => bound_fd S γ A hb
  obtain ⟨C,c⟩ := (J.finite_toSet.image B).bddAbove
  refine ⟨C,fun n z hz => ?_⟩
  obtain ⟨γ,mem,x,hx,rfl⟩ := Set.mem_iUnion₂.mp (h hz)
  exact (b γ n x hx).trans (c ⟨γ,mem,rfl⟩)

theorem CompactEval.pairing_cusp [DrCmp] {r : ℚ} (h : S.CompactEval r)
    (degree : β.HasDeg 1) (cl : d β = 0) :
    S.pairing (Zeta.formH 1 β) (S.cuspClass f) =
      r * ∫ z in F.carrier, S.density (β * S.onOpen (S.df f)) z := by
  obtain ⟨A⟩ := Cutoff.exists_cutoff S f
  obtain ⟨B,b⟩ := bound_F S A hb F
  let D n := S.density (β * S.onOpen (A.form n))
  have bd n : ∀ᵐ z ∂volume.restrict F.carrier, ‖D n z‖ ≤ B :=
    (ae_restrict_mem F.measurableSet).mono (b n)
  have hi n : IntegrableOn (D n) F.carrier :=
    .of_bound F.finite (S.density_continuous _).aestronglyMeasurable B (bd n)
  have L : Tendsto (fun n => ∫ z in F.carrier, D n z) atTop
      (𝓝 (∫ z in F.carrier, S.density (β * S.onOpen (S.df f)) z)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun n => (hi n).aestronglyMeasurable) (integrable_const _) bd (Eventually.of_forall fun z =>
        tendsto_const_nhds.congr' ?_)
    filter_upwards [A.agree (S.u z)] with n e
    have he : (A.form n).EqAt (S.df f) (S.ubC z) := by rw [ubC_coe]; exact e
    simp only [D,density,eval_mul,eval_onOpen,he.eval]
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds
    (L.const_mul (r : ℂ)) (Eventually.of_forall fun n => ?_)
  obtain ⟨κ,e,a,v⟩ := h (A.rep n) (A.deg n) (A.away n) degree cl
  rw [v,S.manifoldIntegral_density F a (by rw [e]; exact hi n),e]

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.CurveModel

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular
open Analytic Form Rankin Elliptic CurveModel
open scoped ComplexConjugate

variable {O : Orbit} {p : Params O} {m : ℕ} {S : CurveModel p.M} {u : (ZMod p.M)ˣ}
  {β : Form (S.Y.pt Qc)}

lemma Params.IsBeta.moderate [GaloisTheory] (h : p.IsBeta m S u β) : S.Moderate β := by
  obtain ⟨B,b,e⟩ := h
  have ha := (u.isUnit.mul p.unit).ne_zero
  have hq : (u : ZMod p.M) * p.q ≠ 0 := by
    intro hz
    apply p.q_ne
    exact u.isUnit.mul_right_inj.mp (hz.trans (mul_zero _).symm)
  have c := (PolyBound.poly_contracted m u.isUnit.ne_zero ha).mul
    ((PolyBound.poly_eis m ha hq).conj)
  exact ((b.smul (PolyBound.const _)).add (c.smul (PolyBound.const _))).congr
    (fun z hz => (e z hz).symm)

private lemma area (a b d : ℂ) :
    Ext.eval Complex.basisOneI ((a • dz +
      b • Ext.ι Complex.conjCLE.toContinuousLinearMap) * (d • dz)) =
      b * d * (2 * Complex.I) := by
  rw [dz, add_mul, smul_mul_smul_comm, smul_mul_smul_comm, map_add, map_smul, map_smul,
    Ext.eval_ι_mul (n := 1), Ext.eval_ι_mul (n := 1)]
  simp [Fin.sum_univ_two,two_mul]

lemma Params.IsBeta.density (h : p.IsBeta m S u β) (f : O) (z : ℍ) :
    S.density (β * S.onOpen (S.df (raiseForm _ f.val))) z =
      tau * (2 * Complex.I * integrand m f.val p.q u p.a z) := by
  obtain ⟨B,_,e⟩ := h
  rw [CurveModel.density, eval_mul, eval_onOpen, df_eval, coe_raiseForm (p.level_dvd' f),
    e _ z.im_pos]
  rw [← dz,area,Complex.real_smul,integrand,Complex.ofReal_pow]
  ring

private def volumeFactor (p : Params O) (m : ℕ) : ℚ :=
  p.M ^ (m+2) / ((m:ℚ)+1)

private lemma volumeFactor_pos (p : Params O) (m : ℕ) : 0 < volumeFactor p m := by
  have := NeZero.pos p.M
  unfold volumeFactor
  positivity

open Zeta

attribute [local irreducible] Cell.coh Cx.Hom.H

variable [GaloisTheory] [DomainSpec] [RankinSpec]

private lemma pair_value [DrCmp] {r} (hr : S.CompactEval r)
    (h : p.IsBeta m S u β) (deg : β.HasDeg 1) (cl : d β = 0) (f : O) :
    S.pairing (formH 1 β) (S.cuspClass (raiseForm _ f.val)) =
      ((r:ℂ) * tau * volumeFactor p m * O.L m f * p.J m f) *
        (f.val.eps (u : ZMod p.M).val)⁻¹ := by
  obtain ⟨F⟩ := DomainSpec.nonempty _ p.hM le_rfl
  rw [hr.pairing_cusp S h.moderate F deg cl]
  have hf := RankinSpec.formula m f.val (GaloisTheory.level_ge_two _) p.hM p.q p.prime
    (by rw [Orbit.level_eq]; exact p.M_eq) u p.a u.isUnit p.unit
    (by rw [Orbit.level_eq]; exact p.a_one) F
  simp_rw [h.density]
  rw [integral_const_mul,integral_const_mul,hf.2]
  unfold volumeFactor Orbit.L Params.J Orbit.signed
  push_cast
  ring

open Cell MumfordTate Geo Betti Matrix

variable [Mixed]

private lemma readout [DrCmp] {r} (hr : S.CompactEval r)
    {I : Type} [Fintype I] [DecidableEq I] {s : S.pairCell.Frames (algebraMap ℚ ℂ) 1 I}
    (Q : S.RelativeQuotient s O m)
    {b : (ZMod p.M)ˣ → Form (S.Y.pt Qc)}
    (deg : ∀ i, (b i).HasDeg 1) (cl : ∀ i, d (b i) = 0) (h : ∀ i, p.IsBeta m S i (b i))
    (q : ℚ) (x)
    (e : x - O.c.val *ᵥ x =
      (q * (tau^(m+2) * tau^(m+2))⁻¹) • ∑ i, p.α i • Q.proj (formH 1 (b i))) :
    p.Readout Q.W (q * r * volumeFactor p m) x := by
  intro f
  rw [e]
  simp only [mulVec_smul,mulVec_sum,Pi.smul_apply,Finset.sum_apply, Q.proj_test,smul_eq_mul]
  rw [Params.coeff,Finset.mul_sum,Finset.mul_sum,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pair_value hr (h i) (deg i) (cl i),
    show wt m = 1 - ((m+2 : ℕ) : ℤ) - ((m+2 : ℕ) : ℤ) by unfold wt; omega,
    zpow_sub₀ tau_ne_zero,zpow_sub₀ tau_ne_zero,zpow_one,zpow_natCast]
  push_cast
  ring

theorem OpenProjection.assemblyStep
    [Weight.Theory] [AnRegular] [Poincare] [KunB] [Geo.Extraction] [ArchTateTheory]
    [ConjJump] [ArchTheorem] [Frames.Existence]
    (norm : IntegrationNormalized) (cal : Calibration) : OpenProjection := by
  constructor
  intro O m
  obtain ⟨p,hp⟩ := cal O m
  use p
  intro S J _ _ r
  obtain ⟨i,⟨s⟩⟩ := Frames.Existence.fin S.pairCell (algebraMap ℚ ℂ) 1
  obtain ⟨Q⟩ := S.relative_quotient s O m p.level_dvd
  obtain ⟨W',pt,re,ex⟩ := hp Q.V Q.W Q.mu
  refine ⟨{
    V := Q.V
    W := Q.W
    mu := Q.mu
    W' := W'
    point := pt
    reindex := re
    pi := Q.pi r
    hom := Q.pi_hom r
    surj := Q.pi_surj r
    proj := Q.proj
    proj_B := Q.proj_B r
    diamond := Q.proj_diamond r p.level_dvd p.D p.D_mem
    hit := ?_
  }⟩
  intro _ q ne
  obtain ⟨t,nt,ht⟩ := S.exists_compact_eval norm
  obtain ⟨x,gen,ex'⟩ := ex _ (mul_ne_zero (mul_ne_zero ne nt) (volumeFactor_pos p m).ne')
  exact ⟨x,gen,fun b deg cl h u e => ex' u (readout ht Q deg cl h q u e)⟩

end OAI.NumberTheory.Transcendence.MixedTate.Modular
