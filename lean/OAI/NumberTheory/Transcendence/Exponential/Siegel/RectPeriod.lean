module

import Mathlib.Algebra.MvPolynomial.Funext
public import OAI.NumberTheory.Transcendence.Exponential.Siegel.CMAPI
public import OAI.NumberTheory.Transcendence.Exponential.Siegel.Observable
import OAI.NumberTheory.Transcendence.Exponential.Siegel.ThetaAnalytic
import OAI.NumberTheory.Transcendence.Exponential.Siegel.Rectangle
import OAI.NumberTheory.Transcendence.Exponential.Siegel.Cayley

/-!
# Comparing periods with the rectangle family

Apply the algebraicity theorem for theta observables to the rectangle family.
On a small neighborhood with theta coordinates, the determinant observable is
nonzero. At a dense set, all coordinates are algebraic, and the determinant
value is an algebraic multiple of a fixed product of periods. At another dense
set likewise for a different product. The algebraicity then forces the ratio
between the products to be algebraic.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Siegel

open Matrix
open scoped Matrix.Norms.Elementwise
open Set Filter Topology

namespace Box
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

lemma analytic_eval (c : Box ι n → ℂ) (x) : AnalyticAt ℂ (eval c) x := by
  unfold eval mon
  exact Finset.analyticAt_fun_sum _ fun e _ => analyticAt_const.mul
    (Finset.analyticAt_fun_prod _ (fun i _ =>
      ((ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ).analyticAt x).pow (e i).val))


lemma unique {c : Box ι n → ℂ} {x} (h : ∀ᶠ y in 𝓝 x, eval c y = 0) : c = 0 := by
  by_contra hc
  apply poly_ne hc
  refine MvPolynomial.funext (fun y => ?_)
  rw [poly_eval,map_zero]
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (fun z _ => analytic_eval c z) (g := fun _ => 0) analyticOnNhd_const
    isPreconnected_univ (mem_univ x) h (mem_univ y)

lemma descend {c : Box ι n → ℂ} (hc : c ≠ 0) :
    ∃ c' : Box ι n → ℂ, c' ≠ 0 ∧ (∀ e, c' e ∈ qbar) ∧
      ∀ x, (∀ i, x i ∈ qbar) → eval c x = 0 → eval c' x = 0 := by
  obtain ⟨e,he⟩ : ∃ e, c e ≠ 0 := by by_contra! h; exact hc (funext h)
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero qbar he

  let L := (Algebra.linearMap qbar ℂ).comp f
  refine ⟨fun e => L (c e), fun h => hf (Subtype.ext (congrFun h e)),
    fun e => (f (c e)).property, fun x hx hz => ?_⟩
  have h : eval (fun e => L (c e)) x = L (eval c x) := by
    rw [eval,eval,map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [mul_comm,mul_comm (c e)]
    exact (L.map_smul (⟨mon e x, prod_mem (fun i _ => pow_mem (hx i) _)⟩ : qbar) (c e)).symm
  rw [h,hz,map_zero]


def graph {R : Type*} (y : ι → R) (z : R) : Option ι → R
  | none => z
  | some i => y i

lemma vertical {c : Box (Option ι) n → ℂ} (hc : ∀ e, c e ∈ qbar)
    {y : ι → ℂ} (hy : ∀ i, y i ∈ qbar) {z : ℂ} (hz : z ∉ qbar)
    (h : eval c (graph y z) = 0) (w) : eval c (graph y w) = 0 := by
  let x : Option ι → Polynomial qbar :=
    graph (fun i => Polynomial.C ⟨y i,hy i⟩) Polynomial.X
  let p := ∑ e, Polynomial.C (⟨c e,hc e⟩ : qbar) * ∏ i, x i ^ (e i).val
  have he (t : ℂ) : Polynomial.aeval t p = eval c (graph y t) := by
    have hx (i) : Polynomial.aeval t (x i) = graph y t i := by
      cases i with
      | none => exact Polynomial.aeval_X t
      | some i =>
        simp only [x,graph,Polynomial.aeval_C]
        rfl
    simp only [p,eval,mon,map_sum,map_mul,map_prod,map_pow,Polynomial.aeval_C,hx]
    rfl
  have hp : p = 0 := by
    by_contra hne
    have ha : IsAlgebraic qbar z := ⟨p,hne,(he z).trans h⟩
    exact hz (mem_algebraicClosure_iff.mpr (ha.isIntegral.trans_isAlgebraic ℚ))
  rw [← he,hp,map_zero]


variable {X : Type*} [TopologicalSpace X] {S : Set X}
  {y : X → ι → ℂ} {z : X → ℂ}

lemma cont_graph (c : Box (Option ι) n → ℂ) (hy : ContinuousOn y S)
    (hz : ContinuousOn z S) :
    ContinuousOn (fun x => eval c (graph (y x) (z x))) S :=
  (continuous_iff_continuousAt.mpr (fun t => (analytic_eval c t).continuousAt)).comp_continuousOn
    (continuousOn_pi.mpr (by
      rintro (_|i)
      · exact hz
      · exact continuousOn_pi.mp hy i))

def DenseWeight (S : Set X) (y : X → ι → ℂ) (z : X → ℂ) (w : ℂ) : Prop :=
  S ⊆ closure {x ∈ S | (∀ i, y x i ∈ qbar) ∧ z x / w ∈ qbar}

lemma two_weight (hy : ContinuousOn y S) (hz : ContinuousOn z S)
    (hne : ∀ x ∈ S, z x ≠ 0) (hi : (interior (y '' S)).Nonempty)
    {c : Box (Option ι) n → ℂ} (hc : c ≠ 0)
    (h : ∀ x ∈ S, eval c (graph (y x) (z x)) = 0)
    {v w : ℂ} (hv : v ≠ 0) (hw : w ≠ 0)
    (hdv : DenseWeight S y z v) (hdw : DenseWeight S y z w) :
    v / w ∈ qbar := by
  let t : Option ι → ℂ := graph (fun _ => 1) v
  let c' := fun e => c e * mon e t

  have ht : ∀ i, t i ≠ 0 := by rintro (_|i); exact hv; exact one_ne_zero
  have hc' : c' ≠ 0 := by
    intro h0
    refine hc (funext fun e => (mul_eq_zero.mp (congrFun h0 e)).resolve_right ?_)
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (ht i))
  obtain ⟨d,hd,ha,hd'⟩ := descend hc'
  have he : EqOn (fun x => eval d (graph (y x) (z x / v))) (fun _ => 0) S := by
    refine EqOn.of_subset_closure ?_ (cont_graph d hy (hz.div_const v))
      continuousOn_const (fun _ hx => hx.1) hdv
    rintro x ⟨hx,hyx,hzx⟩
    refine hd' _ (by rintro (_|i); exact hzx; exact hyx i) ?_
    rw [← h x hx]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hm : (fun i => t i * graph (y x) (z x / v) i) = graph (y x) (z x) := by
      funext i; cases i <;> simp [t,graph]
      field_simp
    unfold c'
    rw [mul_assoc,← mon_mul,hm]
  by_contra hbad
  have hall (u : ℂ) : EqOn (fun x => eval d (graph (y x) u)) (fun _ => 0) S := by
    refine EqOn.of_subset_closure ?_ (cont_graph d hy continuousOn_const)
      continuousOn_const (fun _ hx => hx.1) hdw
    rintro x ⟨hx,hyx,hzx⟩
    refine vertical ha hyx ?_ (he hx) u
    intro hm
    exact hbad ((show z x / w / (z x / v) = v / w by
      field_simp [hne x hx]) ▸ qbar.div_mem hzx hm)

  obtain ⟨b,hb⟩ := hi
  have hproj : Tendsto (fun p : Option ι → ℂ => fun i => p (some i)) (𝓝 (graph b 0)) (𝓝 b) :=
    (continuous_pi fun i => continuous_apply (some i)).continuousAt
  refine hd (unique (x := graph b 0) ?_)
  filter_upwards [hproj (mem_interior_iff_mem_nhds.mp hb)] with p hp
  obtain ⟨x,hx,hxp⟩ := hp
  rw [show p = graph (y x) (p none) by rw [hxp]; funext i; cases i <;> rfl]
  exact hall _ hx

end Box

open NumberField Observable
variable {g : ℕ} {τ : Mat g}


lemma θ_neg (a b) (τ : Mat g) (z) :
    θ (-a) (-b) τ (-z) = θ a b τ z := by
  unfold θ
  rw [← (Equiv.neg _).tsum_eq (θterm (-a) (-b) τ (-z))]
  refine tsum_congr fun n => ?_
  rw [θterm,θterm,Equiv.neg_apply,
    show (fun i => ((-n) i : ℂ)) = -(fun i => (n i : ℂ)) by ext; simp,
    ← neg_add,← neg_add]
  simp only [θexp,mulVec_neg,dotProduct_neg,neg_dotProduct,neg_neg]

lemma θχ_neg (a : TChar g) (τ) (z) :
    θχ (-a) τ z = θχ a τ (-z) := by
  simpa [θχ,Pi.neg_def] using θ_neg (fun i => (a.1 i : ℂ)) (fun i => (a.2 i : ℂ)) τ (-z)

@[simp] lemma θ₀_neg (a : TChar g) (τ) : θ₀ (-a) τ = θ₀ a τ := by simp [θ₀,θχ_neg]

def thetaLog (τ : Mat g) (a : TChar g) (v : Vect g) : ℂ :=
  (fiberGrad (thetaF a.vec) τ ⬝ᵥ v) / θ₀ a τ

lemma grad_dot (h : IsSiegel τ) (a : TChar g) (v) :
    fiberGrad (thetaF a.vec) τ ⬝ᵥ v = fderiv ℂ (θχ a τ) 0 (W τ *ᵥ v) := by
  rw [fiberGrad_dot,fderiv_thetaF h]
  rfl


lemma thetaLog_eq (h : IsSiegel τ) {a : TChar g} (ha : θ₀ a τ ≠ 0) (v) :
    thetaLog τ a v =
      fderiv ℂ (fun z => θχ a τ z / θχ (-a) τ z) 0 (W τ *ᵥ v) / 2 := by
  have ha' : θχ (-a) τ 0 = θχ a τ 0 := θ₀_neg a τ
  have hd : fderiv ℂ (θχ (-a) τ) 0 (W τ *ᵥ v) = -fderiv ℂ (θχ a τ) 0 (W τ *ᵥ v) := by
    rw [funext (θχ_neg a τ)]
    exact fderiv_zero_neg (h.analyticAt_θχ_z a 0).differentiableAt _
  have he := fderiv_ratio_mul (h.analyticAt_θχ_z a 0) (h.analyticAt_θχ_z (-a) 0)
    (by simpa only [θ₀, ha'] using ha) (W τ *ᵥ v)
  rw [ha',hd] at he
  rw [thetaLog,grad_dot h,div_eq_div_iff ha (by norm_num)]
  unfold θ₀ at *
  apply mul_left_cancel₀ ha
  linear_combination -he

lemma bivector_vec (v w z : Vect g) :
    bivector v w *ᵥ z = (z ⬝ᵥ w) • v - (z ⬝ᵥ v) • w := by
  rw [bivector,sub_mulVec,vecMulVec_mulVec,vecMulVec_mulVec,dotProduct_comm w z,dotProduct_comm v z]
  simp


lemma bracket_bivector (v w : Vect g) (a b : TChar g) (τ) :
    bracket (bivector v w) a b τ =
      thetaLog τ a v * thetaLog τ b w - thetaLog τ a w * thetaLog τ b v := by
  rw [bracket,contract,bivector_vec,dotProduct_sub,dotProduct_smul,dotProduct_smul]
  simp only [thetaLog,smul_eq_mul,div_mul_div_comm, ← sub_div]
  ring

open Complex (I)

lemma detect_grad (h : IsSiegel τ) {v : Vect g} (hv : cx (C τ) *ᵥ v = I • v)
    (hz : ∀ a : TChar g, θ₀ a τ ≠ 0 → fiberGrad (thetaF a.vec) τ ⬝ᵥ v = 0) :
    v = 0 := by
  obtain ⟨b,hb⟩ := h.exists_theta_nonzero 0
  by_contra hne
  refine h.W_nonzero hne hv (h.theta_immersion_z hb _ fun a ha => ?_)
  have he := fderiv_ratio_mul (h.analyticAt_θχ_z a 0) (h.analyticAt_θχ_z b 0) hb (W τ *ᵥ v)
  rw [←grad_dot h, ←grad_dot h, hz a ha,hz b hb,mul_zero,mul_zero,sub_self] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hb)


def TensorWeight (τ : Mat g) (q : Tensor g) (u : ℂ) : Prop :=
  cx (C τ) * q + q * (cx (C τ))ᵀ = u • q

variable {q : Tensor g} {u : ℂ}

lemma TensorWeight.equal (h : IsSiegel τ) (hq : TensorWeight τ q u) (hu : u ≠ 0) :
    cx (C τ) * q = q * (cx (C τ))ᵀ := by
  let A := cx (C τ)
  have hs : A * A = -1 := by rw [← cx_mul,h.C_sq,cx_neg,cx_one]
  apply smul_right_injective _ hu
  dsimp only
  unfold TensorWeight at hq
  dsimp [A] at hs
  rw [← Matrix.mul_smul, ← Matrix.smul_mul, ← hq,mul_add,add_mul, ←mul_assoc,hs,mul_assoc,
    mul_assoc,←transpose_mul,hs,transpose_neg,transpose_one]
  simp [add_comm]

lemma TensorWeight.sign (h : IsSiegel τ) (hq : TensorWeight τ q u) :
    cx (C τ) * q * (cx (C τ))ᵀ = (if u = 0 then (1 : ℝ) else -1) • q := by
  have he : q * (cx (C τ))ᵀ * (cx (C τ))ᵀ = -q := by
    rw [mul_assoc,←transpose_mul,←cx_mul,h.C_sq,cx_neg,cx_one]
    simp
  split_ifs with hu
  · rw [show cx (C τ) * q = -(q * (cx (C τ))ᵀ) from eq_neg_of_add_eq_zero_left
      (by rw [hq,hu,zero_smul]),neg_mul,he,neg_neg,one_smul]
  · rw [hq.equal h hu,he,neg_smul,one_smul]

lemma TensorWeight.detect (h : IsSiegel τ) (hq : TensorWeight τ q (I + I)) (hne : q ≠ 0) :
    ∃ a b, θ₀ a τ ≠ 0 ∧ θ₀ b τ ≠ 0 ∧ bracket q a b τ ≠ 0 := by
  have he := hq.equal h (by rw [←two_mul]; exact mul_ne_zero (by norm_num) Complex.I_ne_zero)
  have hl : cx (C τ) * q = I • q := by
    rw [TensorWeight,←he,add_smul] at hq
    apply smul_right_injective _ (show (2:ℂ) ≠ 0 by norm_num)
    simpa only [two_smul] using hq
  have hr : cx (C τ) * qᵀ = I • qᵀ := by
    simpa using congrArg transpose (he.symm.trans hl)
  by_contra! hz
  have hz' (b) (hb : θ₀ b τ ≠ 0) : q *ᵥ fiberGrad (thetaF b.vec) τ = 0 := by
    apply detect_grad h (by rw [mulVec_mulVec,hl,smul_mulVec])
    intro a ha
    exact (div_eq_zero_iff.mp (hz a b ha hb)).resolve_right (mul_ne_zero ha hb)
  have hh (v) : qᵀ *ᵥ v = 0 := by
    apply detect_grad h (by rw [mulVec_mulVec,hr,smul_mulVec])
    intro b hb
    rw [←pull_dot,hz' b hb,zero_dotProduct]
  apply hne
  ext i j
  simpa using congrFun (hh (Pi.single i 1)) j

def BracketArithmetic (q : Tensor g) (v : ℂ) (τ : Mat g) : Prop :=
  IsArithmetic τ ∧ ∀ a b, θ₀ a τ ≠ 0 → θ₀ b τ ≠ 0 → bracket q a b τ / v ∈ qbar

def BracketDense (D : Loc g) (q : Tensor g) (v : ℂ) : Prop :=
  loc D ⊆ closure {τ ∈ loc D | BracketArithmetic q v τ}

variable {D : Loc g} {d : ℕ}

lemma BracketDense.graph {v : ℂ} (hv : BracketDense D q v) {U : Set (Mat g)}
    (hU : IsOpen U) (f : Fin d → TChar g) (a b : TChar g)
    (hab : ∀ τ ∈ U, θ₀ a τ ≠ 0 ∧ θ₀ b τ ≠ 0) :
    Box.DenseWeight (U ∩ loc D) (fun τ i => θ₀ (f i) τ / θ₀ a τ) (bracket q a b) v := by
  intro τ h
  refine closure_mono ?_ (hU.inter_closure ⟨h.1,hv h.2⟩)
  rintro x ⟨hx,hD,ha,hb⟩
  exact ⟨⟨hx,hD⟩,fun i => ha _ _,hb a b (hab x hx).1 (hab x hx).2⟩

theorem bracket_compare [BasisBounds.{0}]
    (ht : Tame D q) (hne : q ≠ 0) (h : τ ∈ loc D) (hq : TensorWeight τ q (I + I))
    {v w : ℂ} (hv : v ≠ 0) (hw : w ≠ 0)
    (hdv : BracketDense D q v) (hdw : BracketDense D q w) :
    v / w ∈ qbar := by
  obtain ⟨a,b,ha,hb,hz⟩ := hq.detect h.1 hne
  obtain ⟨d,⟨p⟩⟩ := loc_param ⟨τ,h⟩
  obtain ⟨f,_,r,hr,hg,he⟩ := p.charted (fun _ h => h.1) τ h a ha
  let y := fun x i => θ₀ (f i) x / θ₀ a x
  let z := bracket q a b
  have hU : ∀ᶠ x in 𝓝 τ, (θ₀ a x ≠ 0 ∧ θ₀ b x ≠ 0) ∧ z x ≠ 0 :=
    (((h.1.analyticAt_θ₀ a).continuousAt.eventually_ne ha).and
      ((h.1.analyticAt_θ₀ b).continuousAt.eventually_ne hb)).and
      ((bracket_analytic h.1 q ha hb).continuousAt.eventually_ne hz)
  obtain ⟨U,hsub,ho,hm⟩ := mem_nhds_iff.mp hU
  have hab : ∀ x ∈ U, θ₀ a x ≠ 0 ∧ θ₀ b x ≠ 0 := fun _ hx => (hsub hx).1
  let S := U ∩ loc D

  have hi : (interior (y '' S)).Nonempty := by
    have hrτ : r (y τ) = τ := he.self_of_nhdsWithin h
    refine ⟨y τ,mem_interior_iff_mem_nhds.mpr ?_⟩
    have hm' : ∀ᶠ t in 𝓝 (y τ), r t ∈ U :=
      hr.continuousAt (ho.mem_nhds (show r (y τ) ∈ U by rwa [hrτ]))
    filter_upwards [hg,hm'] with t ht hm'
    exact ⟨r t,⟨hm',ht.1⟩,ht.2⟩
  have hy : ContinuousOn y S := continuousOn_pi.mpr fun i x hx =>
    (((hx.2.1.analyticAt_θ₀ _).div (hx.2.1.analyticAt_θ₀ _) (hab x hx.1).1).continuousAt).continuousWithinAt
  have hz' : ContinuousOn z S := fun x hx =>
    ((bracket_analytic hx.2.1 q (hab x hx.1).1 (hab x hx.1).2).continuousAt).continuousWithinAt
  obtain ⟨n,c,hc,hrel⟩ := relation p ht (Box.graph f a) (Box.graph (fun _ => a) b)
    (Box.graph (fun _ => false) true) (by simp)
  refine Box.two_weight hy hz' (fun x hx => (hsub hx.1).2) hi hc ?_ hv hw
    (hdv.graph ho f a b hab) (hdw.graph ho f a b hab)
  intro x hx
  rw [← hrel x hx.2]
  · congr 1; funext i; cases i <;> rfl
  · obtain ⟨ha',hb'⟩ := hab x hx.1
    rintro (_|i)
    · exact ⟨hb',fun _ => ha'⟩
    · exact ⟨ha',by simp [Box.graph]⟩

theorem RectPeriod.assemblyStep [BasisBounds.{0}] [RectFamily] [CMArithmetic] :
    RectPeriod where
  period {E} _ _ _ σ c hne hper p q r s hp hq hr hs he := by
    obtain ⟨g,D,x,hx,⟨τ,h⟩,hd,hd',hw⟩ := RectFamily.rectangle p q r s he
    have hlog (t : Mat g) (ht : IsSiegel t) (hc : IsCM t E) (ha : IsArithmetic t)
        (i : CMType E) (hi : σ ∈ i) (v) (hv : i.Pure (C t) v)
        (a) (hne : θ₀ a t ≠ 0) :
        thetaLog t a (σ ∘ v) / c i ∈ qbar := by
      by_cases hv' : v = 0
      · rw [hv',show σ ∘ (0 : Idx g → E) = 0 by ext; simp]
        simp [thetaLog]
      rw [thetaLog_eq ht hne,div_right_comm]
      exact qbar.div_mem
        (hper i hi t ht hc ha v hv hv' a (-a) hne (by simpa using hne)) (by simp)
    have dense (i j : CMType E) (hi : σ ∈ i) (hj : σ ∈ j)
        (hd : loc D ⊆ closure {t ∈ loc D | RectPoint x i j t}) :
        BracketDense D (x.map σ) (c i * c j) := by
      refine hd.trans (closure_mono ?_)
      rintro t ⟨ht,hc,v,w,hv,hw,he⟩
      have ha := CMArithmetic.arithmetic E ht.1 hc
      refine ⟨ht,ha,fun a b ha' hb' => ?_⟩

      have hsub := qbar.sub_mem
        (qbar.mul_mem (hlog t ht.1 hc ha i hi v hv a ha') (hlog t ht.1 hc ha j hj w hw b hb'))
        (qbar.mul_mem (hlog t ht.1 hc ha j hj w hw a ha') (hlog t ht.1 hc ha i hi v hv b hb'))
      rw [div_mul_div_comm,div_mul_div_comm,mul_comm (c j),←sub_div] at hsub
      rw [←he,map_bivector,bracket_bivector]
      exact hsub
    have hw' (t) (ht : t ∈ loc D) (ρ : E →+* ℂ) :
        TensorWeight t (x.map ρ) (p.weight ρ + q.weight ρ) :=
      hw t ht ρ
    have hq' := hw' τ h σ
    rw [CMType.weight_of_mem hp, CMType.weight_of_mem hq] at hq'
    have ht := tame_of_eigen (D := D) x
      (fun ρ => ⟨_, fun t ht => (hw' t ht ρ).sign ht.1⟩) σ
    refine bracket_compare ht ?_ h hq' (mul_ne_zero (hne p hp) (hne q hq))
      (mul_ne_zero (hne r hr) (hne s hs)) (dense p q hp hq hd) (dense r s hr hs hd')
    intro hz
    apply hx
    ext i j
    apply σ.injective
    simpa using congrArg (fun A => A i j) hz

end OAI.NumberTheory.Transcendence.Exponential.Siegel
