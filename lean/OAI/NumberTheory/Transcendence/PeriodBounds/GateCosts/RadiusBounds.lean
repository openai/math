module

public import OAI.NumberTheory.Transcendence.Schanuel.ComplexGL.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import OAI.NumberTheory.Transcendence.Schanuel.Window.DFT

/-!
# Pin chart

Local analytic factorization in elementary operations for thermal
estimates. Related earlier approaches in PeriodRelations MatrixAction.Gauss and Fleck.
We want directly analytic coefficients all vanishing at identity, so
use IFT. Window's DFT lets us work in just two bases for the operations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.Pin

open OAI.NumberTheory.Transcendence.Schanuel ComplexGL Matrix
open Filter Topology
open scoped Matrix.Norms.L2Operator

variable (Q : Type) [Fintype Q] [DecidableEq Q]

structure Needle where
  i : Q
  j : Q
  ne : i ≠ j
  base : ComplexGL Q
  uni : Uni base
  coeff : Matrix Q Q ℂ → ℂ

variable {Q}

local notation "M" => Matrix Q Q ℂ

def turn (N : Needle Q) (Y : M) : ComplexGL Q :=
  N.base⁻¹ * additive N.ne (N.coeff Y) * N.base

def string (L : List (Needle Q)) (Y : M) : ComplexGL Q :=
  (L.map (turn · Y)).prod

lemma string_nil (Y : M) : string [] Y = 1 := rfl

lemma string_cons (N : Needle Q) (L) (Y : M) :
    string (N :: L) Y = turn N Y * string L Y := rfl

lemma string_append (L K : List (Needle Q)) (Y : M) :
    string (L ++ K) Y = string L Y * string K Y := by simp [string]

/-- Radius and constant bound. -/
def Small (r A : ℝ) (f : M → ℂ) : Prop :=
  ∀ Y : M, ‖Y - 1‖ ≤ r → AnalyticAt ℂ f Y ∧ ‖f Y‖ ≤ A * ‖Y - 1‖

structure Chart (Q : Type) [Fintype Q] [DecidableEq Q] where
  r : ℝ
  pos : 0 < r
  A : ℝ
  A_one : 1 ≤ A
  trace : Matrix Q Q ℂ → ℂ
  list : List (Needle Q)
  trace_small : Small r A trace
  small : ∀ N ∈ list, Small r A N.coeff
  factor : ∀ g : ComplexGL Q, ‖g.val - 1‖ ≤ r →
    g = wave (fun _ => trace g.val) * string list g.val
  sl : ∀ g : ComplexGL Q, ‖g.val - 1‖ ≤ r → g.val.det = 1 → trace g.val = 0

private structure Shoot (f D : M → M) : Prop where
  null : f 0 = 1
  hol : AnalyticAt ℂ f 0
  tangent : ∀ Y, fderiv ℂ f 0 Y = D Y

private lemma Shoot.mul {f g A B : M → M} (hf : Shoot f A) (hg : Shoot g B) :
    Shoot (f*g) (A+B) := by
  refine ⟨by simp [hf.null,hg.null], hf.hol.mul hg.hol, fun Y => ?_⟩
  rw [fderiv_mul' hf.hol.differentiableAt hg.hol.differentiableAt]
  simp [hf.null, hg.null, hf.tangent,hg.tangent,add_comm]

private def Fires (D : M → M) : Prop :=
  ∃ L : List (Needle Q), (∀ N ∈ L, AnalyticAt ℂ N.coeff 0 ∧ N.coeff 0 = 0) ∧
    Shoot (fun Y => (string L Y).val) D

private lemma Fires.zero : Fires (0 : M → M) :=
  ⟨[], by simp, show Shoot (fun _ => 1) _ from ⟨rfl,analyticAt_const,by simp⟩⟩

private lemma Fires.add {A B : M → M} (ha : Fires A) (hb : Fires B) : Fires (A+B) := by
  obtain ⟨L,hL,a⟩ := ha
  obtain ⟨K,hK,b⟩ := hb
  refine ⟨L ++ K, fun N n => (List.mem_append.mp n).elim (hL N) (hK N), ?_⟩
  simp_rw [string_append,Units.val_mul]
  exact a.mul b

private lemma Fires.single {i j : Q} (h : i ≠ j) {U : ComplexGL Q} (u : Uni U)
    (W : M →L[ℂ] ℂ) :
    Fires (fun Y => (U⁻¹).val * single i j (W Y) * U.val) := by
  let D : M →ₗ[ℂ] M := {
    toFun Y := (U⁻¹).val * Matrix.single i j (W Y) * U.val
    map_add' := by intros; rw [map_add, single_add,mul_add,add_mul]
    map_smul' := by intros; rw [map_smul, ← smul_single,mul_smul_comm,smul_mul_assoc]; rfl }
  let d := D.toContinuousLinearMap
  refine ⟨[⟨i,j,h,U,u,W⟩], by simpa using W.analyticAt (x := 0), ?_⟩
  simp only [string_cons,string_nil,mul_one,turn,Units.val_mul,additive_val,
    transvection,mul_add,add_mul,mul_one,Units.inv_mul]
  change Shoot (fun Y => 1 + d Y) d
  exact ⟨by simp, analyticAt_const.add (d.analyticAt _), by simp⟩

private lemma offdiag (L : M →ₗ[ℂ] M) {U : ComplexGL Q} (u : Uni U) :
    Fires (fun Y => (U⁻¹).val * (L Y - diagonal (L Y).diag) * U.val) := by
  suffices Fires (∑ i : Q, ∑ j : Q, fun Y =>
      (U⁻¹).val * single i j ((L Y - diagonal (L Y).diag) i j) * U.val) by
    simp only [Finset.sum_fn, ← Finset.sum_mul, ← Finset.mul_sum, ← matrix_eq_sum_single] at this
    exact this
  refine Finset.sum_induction _ _ (fun _ _ => Fires.add) Fires.zero (fun i _ => ?_)
  refine Finset.sum_induction _ _ (fun _ _ => Fires.add) Fires.zero (fun j _ => ?_)
  simp only [Matrix.sub_apply,diagonal_apply,diag_apply]
  split_ifs with h
  · subst i; simp; exact .zero
  simp only [sub_zero]
  let W : M →ₗ[ℂ] ℂ := {
    toFun Y := L Y i j
    map_add' := by simp
    map_smul' := by simp }
  exact .single h u W.toContinuousLinearMap

open Window in
private lemma flat_basis :
    ∃ U : ComplexGL Q, Uni U ∧ ∀ i j, U.val i j * (U⁻¹).val j i = (Fintype.card Q : ℂ)⁻¹ := by
  let n := Fintype.card Q
  let V : ComplexGL (Fin n) := ⟨dft n, (dft n)ᴴ, dft_mul_conjTranspose _, dft_conjTranspose_mul _⟩
  have hv : Uni V := uni_iff.mpr rfl
  refine ⟨_, hv.wire (Fintype.equivFin Q).symm, fun i j => ?_⟩
  rw [← map_inv,wire_apply,wire_apply]
  change dft n _ _ * (dft n)ᴴ _ _ = (n : ℂ)⁻¹
  rw [dft_conjTranspose_apply,dft_apply, div_mul_div_comm, inv_mul_cancel₀ (by simp),
    ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_natCast,one_div]

private def m : M →L[ℂ] ℂ := LinearMap.toContinuousLinearMap {
  toFun Y := Y.trace / Fintype.card Q
  map_add' := by simp [add_div]
  map_smul' := by simp [mul_div_assoc] }

private lemma stitches : Fires (fun Y : M => Y - m Y • (1 : M)) := by
  obtain ⟨U,u,h⟩ := flat_basis (Q := Q)
  let L : M →ₗ[ℂ] M := {
    toFun Y := U.val * diagonal Y.diag * (U⁻¹).val
    map_add' := by intros; rw [diag_add,← add_mul,← mul_add,diagonal_add]; rfl
    map_smul' := by simp [diagonal_smul] }
  have e (Y : M) : diagonal (L Y).diag = m Y • (1 : M) := by
    ext i j
    simp only [diagonal_apply,diag_apply,Matrix.smul_apply,one_apply]
    split
    · rw [smul_eq_mul,mul_one]
      change (U.val * diagonal Y.diag * (U⁻¹).val) i i = Y.trace / Fintype.card Q
      rw [mul_apply,trace,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_diagonal,mul_comm (U.val ..),mul_assoc,h,div_eq_mul_inv]
    · exact (smul_zero ..).symm
  have a := offdiag (Q := Q) .id .one
  simp only [inv_one,Units.val_one,one_mul,mul_one,LinearMap.id_apply] at a
  have b := offdiag L u
  have w (Y : M) :
      (U⁻¹).val * (L Y - diagonal (L Y).diag) * U.val =
        diagonal Y.diag - m Y • (1 : M) := by
    rw [e]
    simp [L,mul_sub,sub_mul,← mul_assoc]
  simp_rw [w] at b
  simpa only [Pi.add_def,sub_add_sub_cancel] using a.add b

private lemma center : Shoot (fun Y : M => (wave (fun _ : Q => m Y)).val)
    (fun Y => m Y • (1 : M)) := by
  have e (Y : M) : (wave (fun _ : Q => m Y)).val = Complex.exp (m Y) • (1 : M) := by
    ext; simp [diagonal_apply,one_apply]
  simp_rw [e]
  refine ⟨by simp, ((m (Q := Q)).analyticAt 0).cexp.smul
    (show AnalyticAt ℂ (fun _ : M => (1 : M)) 0 from analyticAt_const), fun Y => ?_⟩
  rw [(m.hasFDerivAt.cexp.smul_const _).fderiv]
  simp

private lemma back {f : M → M} (h : Shoot f id) :
    ∃ g : M → M, AnalyticAt ℂ g 1 ∧ g 1 = 0 ∧ ∀ᶠ Y in 𝓝 1, f (g Y) = Y := by
  have e : fderiv ℂ f 0 = (ContinuousLinearEquiv.refl ℂ M : M →L[ℂ] M) :=
    ContinuousLinearMap.ext h.tangent
  have d := h.hol.differentiableAt.hasFDerivAt
  rw [e] at d
  have c := h.hol.contDiffAt (n := ⊤)
  have n : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  rw [← h.null]
  exact ⟨_, (c.to_localInverse d n).analyticAt, c.localInverse_apply_image d n,
    (c.hasStrictFDerivAt' d n).eventually_right_inverse⟩

lemma det_string (L : List (Needle Q)) (Y) :
    (string L Y).val.det = 1 := by
  induction L with
  | nil => simp [string_nil]
  | cons N L ih =>
    rw [string_cons,Units.val_mul,det_mul,ih,mul_one,
      turn,Units.val_mul,det_mul,Units.val_mul,det_mul,additive_val,
      det_transvection_of_ne _ _ N.ne,mul_one, ← det_mul, Units.inv_mul,det_one]

private def A0 (f : M → ℂ) := AnalyticAt ℂ f 1 ∧ f 1 = 0

private lemma pattern : ∃ (L : List (Needle Q)) (f : M → ℂ),
    A0 f ∧ (∀ N ∈ L, A0 N.coeff) ∧
    ∀ᶠ Y in 𝓝 1, (wave (fun _ => f Y) * string L Y).val = Y := by
  obtain ⟨L,h,s⟩ := stitches (Q := Q)
  have a := center.mul s
  simp only [Pi.add_def,add_sub_cancel] at a
  obtain ⟨g,hg,g0,inv⟩ := back a
  let k (N : Needle Q) := { N with coeff := N.coeff ∘ g }
  refine ⟨L.map k, m ∘ g, ⟨(m.analyticAt _).comp hg, by simp [g0]⟩,
    fun N hn => ?_, ?_⟩
  · obtain ⟨N,n,rfl⟩ := List.mem_map.mp hn
    obtain ⟨h1,h2⟩ := h N n
    rw [← g0] at h1 h2
    exact ⟨h1.comp hg,h2⟩
  · filter_upwards [inv] with Y hY
    rw [string,List.map_map]
    exact hY

private lemma bound {f : M → ℂ} (hf : A0 f) :
    ∀ᶠ A : ℝ in atTop, ∀ᶠ Y in 𝓝 1, AnalyticAt ℂ f Y ∧ ‖f Y‖ ≤ A * ‖Y - 1‖ := by
  obtain ⟨C,hC⟩ := hf.1.differentiableAt.isBigO_sub.bound
  filter_upwards [eventually_ge_atTop C] with A hA
  filter_upwards [hf.1.eventually_analyticAt,hC] with Y hY h
  refine ⟨hY,?_⟩
  rw [hf.2,sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))

private lemma bound_many (L : List (Needle Q)) (h : ∀ N ∈ L, A0 N.coeff) :
    ∀ᶠ A : ℝ in atTop, ∀ᶠ Y in 𝓝 1, ∀ N ∈ L,
      AnalyticAt ℂ N.coeff Y ∧ ‖N.coeff Y‖ ≤ A * ‖Y - 1‖ := by
  induction L with
  | nil => simp
  | cons N L ih =>
    simp only [List.forall_mem_cons] at *
    filter_upwards [bound h.1,ih h.2] with _ a b using a.and b

lemma exists_chart [Nonempty Q] : Nonempty (Chart Q) := by
  obtain ⟨L,f,hf,hc,eq⟩ := pattern (Q := Q)
  obtain ⟨A,⟨ha,hb⟩,hL⟩ := (((eventually_ge_atTop 1).and (bound hf)).and (bound_many _ hc)).exists
  have sm : ∀ᶠ Y in 𝓝 1, |((Fintype.card Q : ℂ) * f Y).im| < Real.pi := by
    have c : ContinuousAt (fun Y => |((Fintype.card Q : ℂ) * f Y).im|) 1 :=
      (Complex.continuous_im.continuousAt.comp (continuousAt_const.mul hf.1.continuousAt)).abs
    exact c.eventually (gt_mem_nhds (by simp [hf.2, Real.pi_pos]))
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    ((hb.and hL).and (eq.and sm))
  simp only [Metric.mem_closedBall,dist_eq_norm] at h
  refine ⟨⟨r,hr,A,ha,f,L, fun Y hy => (h hy).1.1, fun N n Y hy => (h hy).1.2 N n,
    fun g hg => Units.ext (h hg).2.1.symm, fun g hg d => ?_⟩⟩
  obtain ⟨e,s⟩ := (h hg).2
  have w := congrArg det e
  rw [d,Units.val_mul,det_mul,det_string,mul_one,wave_val,det_diagonal,
    Finset.prod_const,Finset.card_univ,← Complex.exp_nat_mul] at w
  have z := Complex.log_exp (abs_lt.mp s).1 (abs_lt.mp s).2.le
  rw [w,Complex.log_one] at z
  exact (mul_eq_zero.mp z.symm).resolve_left (by simp [Fintype.card_ne_zero])

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.Pin
