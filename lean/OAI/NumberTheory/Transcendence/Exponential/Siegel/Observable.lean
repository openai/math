module

import OAI.NumberTheory.Transcendence.Exponential.Siegel.Cayley
public import OAI.NumberTheory.Transcendence.Exponential.Siegel.Sampling
public import OAI.NumberTheory.Transcendence.Exponential.Siegel.Tensor
import OAI.NumberTheory.Transcendence.Exponential.Siegel.ThetaAnalytic

/-!
# Theta observables, algebraic dependence

We add to theta ratios observables obtained from a fixed tame contravariant
2-tensor contracted with two fiber derivatives (and divided by two theta constants).
By the jet-sampling theorem there is algebraic dependence for any collection of
observables with more entries than the dimension of a slice.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Siegel

open Matrix
open scoped Matrix.Norms.Elementwise
open SliceAtlas
variable {g N : ℕ} {τ : Mat g} {F : JacFn g}

section Analytic
open MatrixAnalytic

private lemma analytic_factor (τ : Mat g) (v : Vect g) :
    AnalyticAt ℂ (fun p => expi (thetaQuad p.1 p.2)) (τ,v) := by
  have hW := (analyticAt_W τ).comp (analyticAt_fst (p := (τ,v)))
  have hf : AnalyticAt ℂ (fun p => fstV p.2) (τ,v) :=
    (analyticAt_pi_iff (f := fun i (p : Mat g × Vect g) => p.2 (Sum.inl i))).mpr fun i => analyticAt_snd.pi_apply (Sum.inl i)
  exact (analyticAt_const.mul (hf.dotProduct (hW.matrix_mulVec analyticAt_snd))).cexp

lemma analytic_thetaF (h : IsSiegel τ) (u v) :
    AnalyticAt ℂ (Function.uncurry (thetaF u)) (τ,v) :=
  (analytic_factor τ v).mul
    (analyticAt_θ analyticAt_const analyticAt_const analyticAt_fst
      (((analyticAt_W _).comp analyticAt_fst).matrix_mulVec analyticAt_snd) h)

lemma analytic_family (h : IsSiegel τ) (hF : F ∈ family g N) (v) :
    AnalyticAt ℂ (Function.uncurry F) (τ,v) := by
  obtain ⟨u,_,z,_,rfl⟩ := hF
  exact analyticAt_const.mul (analytic_thetaF h u v)

lemma diff_family (h : IsSiegel τ) (hF : F ∈ family g N) :
    DifferentiableAt ℂ (F τ) 0 :=
  ((analytic_family h hF 0).comp (f := fun v => (τ,v))
    (analyticAt_const.prod analyticAt_id)).differentiableAt


lemma fderiv_zero_comp {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G] {f : G → ℂ}
    (hf : DifferentiableAt ℂ f 0) (L : E →L[ℂ] G) (v : E) :
    fderiv ℂ (f ∘ L) 0 v = fderiv ℂ f 0 (L v) := by
  rw [fderiv_comp _ (by simpa using hf) L.differentiableAt, L.fderiv, map_zero]
  rfl

lemma fderiv_zero_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → ℂ}
    (hf : DifferentiableAt ℂ f 0) (v) :
    fderiv ℂ (fun x => f (-x)) 0 v = -fderiv ℂ f 0 v := by
  simpa [Function.comp_def] using fderiv_zero_comp hf (-ContinuousLinearMap.id ℂ E) v

lemma diff_θ (h : IsSiegel τ) (a b z) : DifferentiableAt ℂ (θ a b τ) z :=
  (analyticAt_θ analyticAt_const analyticAt_const analyticAt_const analyticAt_id h).differentiableAt

lemma thetaF_zero (τ : Mat g) (u) : thetaF u τ 0 = θ (fstV u) (sndV u) τ 0 := by
  simp [thetaF,thetaQuad]


lemma diff_thetaF (h : IsSiegel τ) (u) : DifferentiableAt ℂ (thetaF u τ) 0 :=
  ((analytic_thetaF h u 0).comp (f := fun v => (τ,v))
    (analyticAt_const.prod analyticAt_id)).differentiableAt

lemma fderiv_thetaF (h : IsSiegel τ) (u v) :
    fderiv ℂ (thetaF u τ) 0 v =
      fderiv ℂ (θ (fstV u) (sndV u) τ) 0 (W τ *ᵥ v) := by
  let f := fun v => expi (thetaQuad τ v)
  have hf : DifferentiableAt ℂ f 0 :=
    ((analytic_factor τ 0).comp (f := fun v => (τ,v))
      (analyticAt_const.prod analyticAt_id)).differentiableAt
  have hf0 : f 0 = 1 := by simp [f,thetaQuad]
  have hd := fderiv_zero_neg hf v
  rw [show (fun x => f (-x)) = f from funext fun x => by
    simp [f,thetaQuad,mulVec_neg,show fstV (-x) = -fstV x by rfl]] at hd
  have hd0 : fderiv ℂ f 0 v = 0 := by linear_combination hd / 2
  let L := (W τ).mulVecLin.toContinuousLinearMap
  let t := θ (fstV u) (sndV u) τ
  have ht : DifferentiableAt ℂ (t ∘ L) 0 := (diff_θ h _ _ _).comp _ L.differentiableAt
  change fderiv ℂ (fun x => f x * (t ∘ L) x) 0 v = _

  rw [fderiv_fun_mul hf ht,hf0,one_smul,_root_.add_apply,
    _root_.smul_apply,hd0,smul_zero,add_zero]
  exact fderiv_zero_comp (diff_θ h _ _ _) L v

end Analytic

section Growth
open Metric

variable {B : RealMat g}

lemma θterm_move (τ : Mat g) (hB : B.PosSemidef) {z : ℂ} (hz : 0 ≤ z.im)
    (a : Fin g → ℝ) (b w n) :
    ‖θterm (Complex.ofReal ∘ a) b (move τ B z) w n‖ ≤
      ‖θterm (Complex.ofReal ∘ a) b τ w n‖ := by
  let u := fun i => (n i : ℝ) + a i
  have hu : (fun i => (n i : ℂ)) + Complex.ofReal ∘ a = Complex.ofReal ∘ u := by
    ext; simp [u]
  rw [θterm,θterm,hu,norm_θexp_real,norm_θexp_real,Y_move,add_mulVec,
    smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul]
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr Real.pi_pos.le)
  gcongr
  exact le_add_of_nonneg_right
    (mul_nonneg hz (by simpa using hB.dotProduct_mulVec_nonneg u))

lemma θ_move (h : IsSiegel τ) (hB : B.PosSemidef)
    {a : Fin g → ℂ} (ha : ∃ x, a = Complex.ofReal ∘ x) (b) :
    ∃ M D : ℝ, ∀ z : ℂ, 0 ≤ z.im →
      ‖θ a b (move τ B z) 0‖ ≤ M ∧ ‖fderiv ℂ (θ a b (move τ B z)) 0‖ ≤ D := by

  obtain ⟨m,hm,hmaj⟩ := θterm_majorant (a := fun _ => a) (b := fun _ => b)
    (f := fun _ => τ) (x := 0)
    continuousAt_const continuousAt_const continuousAt_const h continuousAt_id
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp hmaj
  let M := ∑' i, m i
  refine ⟨M, (M + M) / r, fun z hz => ?_⟩
  have hbd (w) (hw : w ∈ ball 0 r) : ‖θ a b (move τ B z) w‖ ≤ M :=
    tsum_of_norm_bounded hm.hasSum (fun n => by
      obtain ⟨x,rfl⟩ := ha
      exact (θterm_move τ hB hz x b w n).trans (hb hw n))
  have h0 := hbd 0 (mem_ball_self hr)
  exact ⟨h0, Complex.norm_fderiv_le_div_of_mapsTo_ball
    (fun _ _ => (diff_θ (h.move_up hB hz) _ _ _).differentiableWithinAt)
    (fun _ hw => (dist_le_norm_add_norm _ _).trans (add_le_add (hbd _ hw) h0)) hr⟩


lemma regular_value (hN : N ≠ 0) (hF : F ∈ family g N) :
    Regular (fun τ => F τ 0) where
  analytic τ h := (analytic_family h hF 0).comp (f := fun x => (x,0))
    (analyticAt_id.prod analyticAt_const)
  growth τ h B hB := by
    obtain ⟨u,hu,c,_,rfl⟩ := hF
    obtain ⟨M,D,hb⟩ := θ_move h hB (hu.fst.real hN) (sndV u)
    refine UpGrowth.of_bound (b := ‖c‖ * M) ?_
    simp only [Function.comp_apply,thetaF_zero,norm_mul]
    exact fun z hz => mul_le_mul_of_nonneg_left (hb z hz).1 (norm_nonneg _)

lemma regular_deriv (hN : N ≠ 0) (hF : F ∈ family g N) (v : Vect g) :
    Regular (fun τ => fderiv ℂ (F τ) 0 v) where
  analytic τ h := Analytic.AnalyticAt.clm_apply
    (Analytic.analyticAt_fderiv_snd (analytic_family h hF 0)) analyticAt_const
  growth τ h B hB := by
    obtain ⟨u,hu,c,_,rfl⟩ := hF
    obtain ⟨M,D,hb⟩ := θ_move h hB (hu.fst.real hN) (sndV u)
    have hD := (norm_nonneg _).trans (hb 0 le_rfl).2
    let x := W τ *ᵥ v
    let y := cx B *ᵥ fstV v
    refine ⟨1, ‖c‖ * (D * (‖x‖ + ‖y‖)), by positivity, fun z hz h1 => ?_⟩
    have hs := h.move_up hB hz

    have he : W (move τ B z) *ᵥ v = x + z • y := by
      simp only [x,y,W_mulVec,move,add_mulVec,smul_mulVec]
      abel
    simp only [Function.comp_apply]
    rw [fderiv_const_mul (diff_thetaF hs u), _root_.smul_apply, fderiv_thetaF hs,he,
      norm_smul,pow_one,mul_assoc,mul_assoc D]
    refine mul_le_mul_of_nonneg_left
      ((ContinuousLinearMap.le_of_opNorm_le _ (hb z hz).2 _).trans
        (mul_le_mul_of_nonneg_left ?_ hD)) (norm_nonneg _)
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,add_mul,mul_comm ‖y‖]
    exact add_le_add (le_mul_of_one_le_right (norm_nonneg _) h1) le_rfl

end Growth

def fiberGrad (F : JacFn g) (τ : Mat g) : Vect g :=
  fun i => fderiv ℂ (F τ) 0 (Pi.single i 1)

lemma fiberGrad_dot (F : JacFn g) (τ) (v) :
    fiberGrad F τ ⬝ᵥ v = fderiv ℂ (F τ) 0 v := by
  have hv : ∑ i, v i • Pi.single i (1 : ℂ) = v := by
    ext; simp [Finset.sum_apply, Pi.single_apply]
  rw [dotProduct_comm,dotProduct]
  simp only [fiberGrad, ← smul_eq_mul, ← map_smul, ← map_sum,hv]


structure Moved (τ : Mat g) (P : Gamma g) (s : ℂ) (F F' : JacFn g) : Prop where
  value : F τ 0 = s * F' (P.act τ) 0
  grad : (P.mx ℂ)ᵀ *ᵥ fiberGrad F τ = s • fiberGrad F' (P.act τ)

variable {P : Gamma g} {s : ℂ} {G F' G' : JacFn g}

lemma Transform.moved (ht : Transform N τ P s) (h : IsSiegel τ) (hF : F ∈ family g N) :
    ∃ F' ∈ family g N, Moved τ P s F F' := by
  obtain ⟨F',hF',he⟩ := ht.2 F hF
  refine ⟨F',hF',by simpa using he 0,?_⟩
  let L := (P.mx ℂ).mulVecLin.toContinuousLinearMap
  have hf : F τ ∘ L = fun w => s * F' (P.act τ) w := funext he
  have hdot (v) : ((P.mx ℂ)ᵀ *ᵥ fiberGrad F τ) ⬝ᵥ v =
      (s • fiberGrad F' (P.act τ)) ⬝ᵥ v := by
    rw [pull_dot,transpose_transpose,smul_dotProduct,fiberGrad_dot,fiberGrad_dot]
    change fderiv ℂ (F τ) 0 (L v) = _
    rw [← fderiv_zero_comp (diff_family h hF),hf,fderiv_const_mul
      (diff_family (P.siegel h) hF'), _root_.smul_apply]
  exact funext fun i => by simpa using hdot (Pi.single i 1)

def contract (q : Tensor g) (τ : Mat g) (F G : JacFn g) : ℂ :=
  fiberGrad F τ ⬝ᵥ q *ᵥ fiberGrad G τ

lemma regular_contract (hN : N ≠ 0) (q : Tensor g)
    (hF : F ∈ family g N) (hG : G ∈ family g N) :
    Regular (fun τ => contract q τ F G) :=
  Regular.sum fun i => (regular_deriv hN hF (Pi.single i 1)).mul (Regular.sum fun j =>
    (Regular.const (q i j)).mul (regular_deriv hN hG (Pi.single j 1)))

lemma Moved.contract_scale (hf : Moved τ P s F F') (hg : Moved τ P s G G')
    (q : Tensor g) :
    contract q τ F G = s ^ 2 * contract (P.tensor q) (P.act τ) F' G' := by
  unfold contract
  conv => lhs; rw [← P.mx_tensor q]
  rw [←mulVec_mulVec,←mulVec_mulVec,hg.grad,dotProduct_comm,pull_dot,hf.grad,
    mulVec_smul,smul_dotProduct,dotProduct_smul,dotProduct_comm]
  simp only [smul_eq_mul,sq,mul_assoc]

namespace Observable

def num (q : Tensor g) (τ : Mat g) (F G : JacFn g) : Bool → ℂ
  | false => F τ 0 * G τ 0
  | true => contract q τ F G

def den (τ : Mat g) (F G : JacFn g) : Bool → ℂ
  | false => G τ 0 * G τ 0
  | true => F τ 0 * G τ 0

lemma moved_num (hf : Moved τ P s F F') (hg : Moved τ P s G G')
    (q : Tensor g) (b) :
    num q τ F G b = s ^ 2 * num (P.tensor q) (P.act τ) F' G' b := by
  cases b
  · rw [num,num,hf.value,hg.value]; ring
  · exact hf.contract_scale hg q

lemma moved_den (hf : Moved τ P s F F') (hg : Moved τ P s G G')
    (b) : den τ F G b = s ^ 2 * den (P.act τ) F' G' b := by
  cases b
  · rw [den,den,hg.value]; ring
  · rw [den,den,hf.value,hg.value]; ring

lemma regular_num (hN : N ≠ 0) (q : Tensor g)
    (hF : F ∈ family g N) (hG : G ∈ family g N) (b) :
    Regular (fun τ => num q τ F G b) := by
  cases b
  · exact (regular_value hN hF).mul (regular_value hN hG)
  · exact regular_contract hN q hF hG

lemma regular_den (hN : N ≠ 0) (hF : F ∈ family g N) (hG : G ∈ family g N) (b) :
    Regular (fun τ => den τ F G b) := by
  cases b
  · exact (regular_value hN hG).mul (regular_value hN hG)
  · exact (regular_value hN hF).mul (regular_value hN hG)


@[ext]
structure Label (ι : Type) (D : Loc g) (q : Tensor g) (N : ℕ) where
  dom : Loc g
  ten : Tensor g
  orbit : ∃ P : Gamma g, dom = P.slice D ∧ ten = P.tensor q
  left : ι → family g N
  right : ι → family g N

variable {d : ℕ} {ι : Type} [Fintype ι] {D : Loc g} {q : Tensor g}


omit [Fintype ι] in
lemma uniform (p : Param (loc D) d) :
    ∃ k ≠ 0, ∀ l : Label ι D q N, l.dom.ProjDen k := by
  obtain ⟨x,hx⟩ := p.isConnected.nonempty
  have h := (p.left x hx).1
  obtain ⟨k,hk⟩ := Loc.exists_projDen h
  refine ⟨k,hk.1,fun l => ?_⟩
  obtain ⟨P,hP,_⟩ := l.orbit
  rw [hP]
  exact hk.slice h P

def atlas (p : Param (loc D) d) (ht : Tame D q) (hN : N ≠ 0) :
    SliceAtlas g d (Label ι D q N) where
  D := Label.dom
  uniform := uniform p
  param l := by obtain ⟨P,h,_⟩ := l.orbit; rw [h]; exact P.param p
  finite {K} hK hs := by
    obtain ⟨k,_,hu⟩ := uniform (ι := ι) (q := q) (N := N) p
    let := (finite_family g hN).fintype
    refine Set.Finite.of_finite_image (f := fun l => (l.dom,l.ten,l.left,l.right)) ?_ ?_
    · refine ((Loc.finite_projDen hK hs k).prod ((ht K hK hs).prod Set.finite_univ)).subset ?_
      rintro _ ⟨l,hl,rfl⟩
      obtain ⟨P,h,h'⟩ := l.orbit
      exact ⟨⟨hu l,hl⟩,⟨P, show (loc (P.slice D) ∩ K).Nonempty from by rwa [← h],h'.symm⟩,trivial⟩
    · intro l _ l' _ he
      simp only [Prod.mk.injEq] at he
      exact Label.ext he.1 he.2.1 he.2.2.1 he.2.2.2

lemma balanced (p : Param (loc D) d) (ht : Tame D q) (hN : N ≠ 0) (he : 2 ∣ N)
    (b : ι → Bool) :
    (atlas (ι := ι) p ht hN).Balanced 2
      (fun l τ i => num l.ten τ (l.left i) (l.right i) (b i))
      (fun l τ i => den τ (l.left i) (l.right i) (b i)) where
  left l i := regular_num hN _ (l.left i).property (l.right i).property _
  right l i := regular_den hN (l.left i).property (l.right i).property _
  transport l τ h P hP := by
    obtain ⟨s,hs⟩ := hP N he
    choose L hL hmL using fun i => hs.moved h.1 (l.left i).property
    choose R hR hmR using fun i => hs.moved h.1 (l.right i).property
    let l' : Label ι D q N := {
      dom := P.slice l.dom
      ten := P.tensor l.ten
      orbit := by
        obtain ⟨Q,hQ,hQ'⟩ := l.orbit
        rw [hQ,hQ']
        exact ⟨Q * P,(Q.mul_slice P D).symm,(Q.mul_tensor P q).symm⟩
      left := fun i => ⟨L i,hL i⟩
      right := fun i => ⟨R i,hR i⟩
    }
    exact ⟨l', P.act_mem h, s, hs.1, fun i => moved_num (hmL i) (hmR i) _ _,
      fun i => moved_den (hmL i) (hmR i) _⟩


def defined (τ : Mat g) (α β : TChar g) (b : Bool) : Prop :=
  θ₀ β τ ≠ 0 ∧ (b = true → θ₀ α τ ≠ 0)

def bracket (q : Tensor g) (α β : TChar g) (τ : Mat g) : ℂ :=
  contract q τ (thetaF α.vec) (thetaF β.vec) / (θ₀ α τ * θ₀ β τ)

def value (q : Tensor g) (τ : Mat g) (α β : TChar g) : Bool → ℂ
  | false => θ₀ α τ / θ₀ β τ
  | true => bracket q α β τ

lemma value_eq {α β : TChar g} {b} (h : defined τ α β b) (q : Tensor g) :
    value q τ α β b =
      num q τ (thetaF α.vec) (thetaF β.vec) b /
      den τ (thetaF α.vec) (thetaF β.vec) b := by
  cases b
  · rw [value,num,den,thetaF_const,thetaF_const,mul_div_mul_right _ _ h.1]
  · rw [value,num,den,thetaF_const,thetaF_const,bracket]

lemma den_ne {α β : TChar g} {b} (h : defined τ α β b) :
    den τ (thetaF α.vec) (thetaF β.vec) b ≠ 0 := by
  cases b
  · rw [den,thetaF_const]; exact mul_ne_zero h.1 h.1
  · rw [den,thetaF_const,thetaF_const]; exact mul_ne_zero (h.2 rfl) h.1


lemma bracket_analytic (h : IsSiegel τ) (q : Tensor g) {α β : TChar g}
    (hα : θ₀ α τ ≠ 0) (hβ : θ₀ β τ ≠ 0) :
    AnalyticAt ℂ (bracket q α β) τ := by
  obtain ⟨N,hN,_,hl⟩ := exists_level (fun b : Bool => if b then β else α)
  exact ((regular_contract hN q (hl false).family (hl true).family).analytic τ h).div
    ((h.analyticAt_θ₀ α).mul (h.analyticAt_θ₀ β)) (mul_ne_zero hα hβ)

theorem relation [BasisBounds.{0}] [DecidableEq ι]
    (p : Param (loc D) d) (ht : Tame D q)
    (α β : ι → TChar g) (b : ι → Bool) (hd : d < Fintype.card ι) :
    ∃ n, ∃ c : Box ι n → ℂ, c ≠ 0 ∧
      ∀ τ ∈ loc D, (∀ i, defined τ (α i) (β i) (b i)) →
        Box.eval c (fun i => value q τ (α i) (β i) (b i)) = 0 := by
  obtain ⟨N,hN,he,hl⟩ := exists_level (Sum.elim α β)
  obtain ⟨n,c,hne,hc⟩ := (balanced p ht hN he b).relation hd
  let l : Label ι D q N := {
    dom := D
    ten := q
    orbit := ⟨1, (Gamma.one_slice D).symm, (Gamma.one_tensor q).symm⟩
    left := fun i => ⟨_, (hl (.inl i)).family⟩
    right := fun i => ⟨_, (hl (.inr i)).family⟩
  }

  refine ⟨n,c,hne,fun τ h hdef => ?_⟩
  rw [funext (fun i => value_eq (hdef i) q)]
  exact hc l τ h (fun i => den_ne (hdef i))

end Observable

lemma Param.algBound [BasisBounds.{0}] {d : ℕ} {D : Loc g} (p : Param (loc D) d) :
    ThetaAlgBound (loc D) d := by
  intro a b
  obtain ⟨n,c,hne,hc⟩ := Observable.relation p (tame_zero D) a b (fun _ => false) (by simp)
  refine ⟨Box.poly c, Box.poly_ne hne,fun τ h hne => ?_⟩
  rw [Box.poly_eval]
  exact hc τ h (fun i => ⟨hne i, by simp⟩)

theorem SliceThetaUniform.assemblyStep [BasisBounds.{0}] : SliceThetaUniform where
  slice D h := by
    obtain ⟨d,⟨p⟩⟩ := loc_param h
    exact ⟨d, ⟨p⟩, p.charted (fun _ h => h.1), p.algBound⟩

end OAI.NumberTheory.Transcendence.Exponential.Siegel
