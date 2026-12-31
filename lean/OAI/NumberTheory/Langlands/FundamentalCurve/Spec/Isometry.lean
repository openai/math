module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Explain
import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Zoom
import Mathlib.MeasureTheory.Integral.Prod

/-!
# A call bound forces the model isometric
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spec

open ArithmeticIntersections ED Arith MeasureTheory Filter Set
open scoped Ac Topology

attribute [local instance] rankCC heightInner

variable [Division] {d d' : Type} [Fintype d] [Fintype d']
  {R : Arith} [R.Full] {P : R.B} {s : Scalar R}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [FiniteDimensional ℝ V] [BorelSpace V]
  {r : Label (P ⊗ₒ P) (Rotation V)} {u : Label P (Rotation V)}
  {F : Test P d V} {B : Test P d' V}
  {e : V →L[ℝ] s.H}

def latent (e : V →L[ℝ] s.H) (q : ℚ) (x : d → ℤ) (a : Swatch d V) : ℝ :=
  q * ‖e (sample a (mark x))‖ ^ 2

omit [R.Full] [MeasurableSpace V] [FiniteDimensional ℝ V] [BorelSpace V] in
@[fun_prop] theorem continuous_latent (e : V →L[ℝ] s.H) (q : ℚ) (x : d → ℤ) :
    Continuous (latent e q x) := by
  unfold latent
  fun_prop

omit [Division] [InnerProductSpace ℝ V] [MeasurableSpace V] [FiniteDimensional ℝ V] [BorelSpace V] in
@[fun_prop] theorem continuous_score (q : ℚ) (x : d → ℤ) :
    Continuous (score (V := V) q x) := by
  unfold score combo
  fun_prop

def LatentCall (s : Scalar R) (u : Label P (Rotation V)) (F : Test P d V)
    (e : V →L[ℝ] s.H) : Prop :=
  ∀ q x t, Bundle.dPlus (F.full (theta q x)) t =
    brank (F.full 0) * ∫ a, max (latent e q x a - t) 0 ∂(F.color u).law


omit [R.Full] [MeasurableSpace V] [FiniteDimensional ℝ V] [BorelSpace V] in
theorem latent_eq (hi : Isometry e) (q : ℚ) (x : d → ℤ) (a : Swatch d V) :
    latent e q x a = score q x a.1 := by
  unfold latent score
  rw [hi.norm_map_of_map_zero (map_zero e), sample_apply]
  unfold mark
  rw [rowEval_cast]
  simp

theorem LatentCall.firm (h : LatentCall s u F e) (K : Setting s r u)
    (hv : F.Valid s r) (hi : Isometry e) : Firm F := by
  intro q x t
  rw [h q x t, K.law_left hv, integral_map measurable_fst.aemeasurable
    (by fun_prop)]
  simp_rw [latent_eq hi]


namespace Model

variable [Division.Laws] [PencilExtension.{0}] (m : Model s u F e)
  (K : Setting s r u) (h : Reference s r F)
include m K h

theorem conditional (q : ℚ) (x : d → ℤ) {E} (he : MeasurableSet E) :
    (∫ a in Prod.fst ⁻¹' E, latent e q x a ∂(F.color u).law) =
    ∫ a in Prod.fst ⁻¹' E, score q x a.1 ∂(F.color u).law := by
  obtain ⟨v,hv⟩ := m.reads
  let := v.prob
  have eq := K.price_int h.toPartner h.valid x 0
    (measurable_fst.fst he)
  have z : (rightRow (row (0 : d → ℤ)) : d ⊕ d → ℂ) = 0 := by
    funext i; cases i <;> simp [rightRow,row]
  have set_eq :
      rel (Y' := d → V) (G := Rotation V) ⁻¹' ((fun a => a.1.1) ⁻¹' E) =
      (Prod.fst ⁻¹' E) ×ˢ univ := by ext; simp [rel]
  dsimp only at eq
  rw [z, add_zero, set_eq, v.left v _ _ ((measurable_fst he).prod MeasurableSet.univ),
    ← Measure.prod_restrict, integral_fun_fst] at eq

  have z' : mark (0 : d → ℤ) = 0 := by funext; simp [mark]
  have qx (a : Swatch d V) : ‖sample a (mark x)‖ = ‖combo x a.1‖ := by
    unfold mark; simp [sample_apply]
  simp only [z', map_zero, add_zero, qx, Measure.restrict_univ] at eq
  rw [integral_fun_fst (fun a : Swatch d V => ‖combo x a.1‖ ^ 2)] at eq
  simp at eq
  unfold latent score
  rw [integral_const_mul, integral_const_mul, ← eq]
  congr 1
  exact integral_congr_ae (ae_restrict_of_ae (hv.mono fun _ ha => (ha.2 x).symm))


end Model

omit [Division] in
theorem continuous_payoff {Y : Type} [MeasurableSpace Y] {μ : Measure Y}
    [IsFiniteMeasure μ] {f : Y → ℝ} (hf : Integrable f μ) :
    Continuous (fun t => ∫ a, max (f a - t) 0 ∂μ) := by
  rw [continuous_iff_continuousAt]
  intro t
  refine continuousAt_of_dominated (bound := fun a => max (f a - (t - 1)) 0)
    (Eventually.of_forall fun x => ((hf.sub (integrable_const x)).sup
      (integrable_const 0)).aestronglyMeasurable)
    ?_ ((hf.sub (integrable_const _)).sup (integrable_const _))
    (Eventually.of_forall fun _ => by fun_prop)
  filter_upwards [lt_mem_nhds (show t - 1 < t by linarith)] with x hx
  exact Eventually.of_forall fun a => by
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le_max (sub_le_sub_left hx.le _) le_rfl


namespace Model

variable [Division.Laws] [PencilExtension.{0}]
  (m : Model s u F e)
  (K : Setting s r u) (h : Reference s r F)
  (c : LatentCall s u F e)
  (hv : ∀ x, x ≠ 0 → Dense {t | VisibleCall F x t})
include m K h c hv

theorem ae_score (x : d → ℤ) :
    latent e (-2) x =ᵐ[(F.color u).law] fun a => score (-2) x a.1 := by
  by_cases hx : x = 0
  · have z : mark (0 : d → ℤ) = 0 := by funext; simp [mark]
    exact Eventually.of_forall fun _ => by simp [hx, latent, z, score, combo]
  have i := (m.tight.memLp (continuous_latent e (-2) x) 1).integrable le_rfl
  have j := (m.tight.memLp ((continuous_score (-2) x).comp continuous_fst) 1).integrable le_rfl
  refine ae_eq_of_calls i j (by fun_prop)
    (fun _ hE => m.conditional K h _ _ ((continuous_score _ _).measurable hE)) ?_
  refine fun t => closure_minimal ?_ (isClosed_le (continuous_payoff i) (continuous_payoff j))
    (hv x hx t)
  intro t ht
  change VisibleCall F x t at ht
  unfold VisibleCall at ht
  rw [c, K.law_left h.valid, integral_map measurable_fst.aemeasurable
    (by fun_prop)] at ht
  exact le_of_mul_le_mul_left ht (K.full h.valid).pos


theorem isometry : Isometry e := by
  obtain ⟨v,_⟩ := m.reads
  let := v.prob
  obtain ⟨a,ha,eq⟩ := ((K.surj h).and (ae_all_iff.mpr (m.ae_score K h c hv))).exists
  have hi (x : d → ℤ) :
      ‖e (sample a (mark x))‖ = ‖sample a (mark x)‖ := by
    have hxa : ‖sample a (mark x)‖ = ‖combo x a.1‖ := by
      unfold mark; simp [sample_apply]
    specialize eq x
    unfold latent score at eq
    dsimp only at eq
    rw [← hxa] at eq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (mul_left_cancel₀ (by norm_num) eq)
  refine AddMonoidHomClass.isometry_of_norm e ?_
  intro y
  obtain ⟨x,rfl⟩ := ha y
  refine denseRange_probe.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  rintro ⟨j,n⟩
  change ‖e (sample a ((n : ℝ)⁻¹ • mark j))‖ = _
  rw [map_smul, map_smul, norm_smul, hi, ← norm_smul]

  rw [← map_smul]; rfl

omit hv in
theorem isometry_of_firm (hf : Firm F) : Isometry e := by
  apply m.isometry K h c
  intro x _ t
  apply subset_closure
  exact (hf (-2) x t).le

end Model

end OAI.NumberTheory.Langlands.FundamentalCurve.Spec

