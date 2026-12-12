module

public import OAI.NumberTheory.Transcendence.Exponential.Siegel.IntCast
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Order

/-!
# Some compactness and Euclidean lattice lemmas
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Siegel

open Matrix
open scoped Matrix.Norms.Elementwise

section Compact

variable {A : Type*} [TopologicalSpace A] {K : Set A}

lemma compact_bound (hK : IsCompact K) {f : A → ℝ} (hf : ContinuousOn f K) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, f x ≤ c := by
  obtain ⟨c,h⟩ := hK.exists_bound_of_continuousOn hf
  exact ⟨max 1 c, by positivity, fun x hx => le_max_of_le_right ((le_abs_self _).trans (h x hx))⟩

lemma compact_pos (hK : IsCompact K) {f : A → ℝ} (hf : ContinuousOn f K)
    (hp : ∀ x ∈ K, 0 < f x) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, c ≤ f x := by
  rcases K.eq_empty_or_nonempty with rfl | h
  · exact ⟨1, one_pos, by simp⟩
  obtain ⟨x,hx,hm⟩ := hK.exists_isMinOn h hf
  exact ⟨f x, hp x hx, fun _ hy => hm hy⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma quad_lower_bound (hK : IsCompact K) (f : A → E → ℝ)
    (hf : ContinuousOn (Function.uncurry f) (K ×ˢ Set.univ))
    (hp : ∀ x ∈ K, ∀ v : E, v ≠ 0 → 0 < f x v)
    (hs : ∀ x ∈ K, ∀ (a : ℝ) v, f x (a • v) = a ^ 2 * f x v) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ v, c * ‖v‖ ^ 2 ≤ f x v := by
  obtain ⟨c,hc,h⟩ := compact_pos (hK.prod (isCompact_sphere (0:E) 1))
    (hf.mono (fun _ h => ⟨h.1,trivial⟩))
    (fun _ h => hp _ h.1 _ (Metric.ne_of_mem_sphere h.2 one_ne_zero))
  refine ⟨c, hc, fun x hx v => ?_⟩
  by_cases hv : v = 0
  · subst v
    have := hs x hx 0 0
    simp at this
    simp [this]
  have h' : c ≤ f x (‖v‖⁻¹ • v) :=
    h (_,_) ⟨hx, by simp [norm_smul, hv]⟩
  rw [hs x hx, inv_pow, ← div_eq_inv_mul] at h'
  exact (le_div_iff₀ (by positivity)).mp h'

end Compact

variable {m n : Type*} [Fintype n]

lemma finite_int_bound (b : ℝ) : {a : ℤ | ‖(a : ℝ)‖ ≤ b}.Finite := by
  simpa [Metric.closedBall, Set.preimage] using
    (Int.isClosedEmbedding_coe_real.isCompact_preimage (isCompact_closedBall 0 b)).finite
      DiscreteTopology.isDiscrete

lemma finite_iv_bound (b : ℝ) : {v : n → ℤ | ‖iv ℝ v‖ ≤ b}.Finite :=
  (Set.Finite.pi' fun _ => finite_int_bound b).subset
    fun v hv i => (norm_le_pi_norm (iv ℝ v) i).trans hv

lemma finite_ix_bound [Fintype m] (b : ℝ) : {A : Matrix m n ℤ | ‖ix ℝ A‖ ≤ b}.Finite :=
  (Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => finite_int_bound b).subset
    fun A h i j => ((ix ℝ A).norm_entry_le_entrywise_sup_norm (i := i) (j := j)).trans h

lemma one_le_iv {v : n → ℤ} (hv : v ≠ 0) : 1 ≤ ‖iv ℝ v‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  refine le_trans ?_ (norm_le_pi_norm _ i)
  rw [iv_apply, Real.norm_eq_abs]
  exact_mod_cast Int.one_le_abs hi

/-- Quadratic form value. -/
def qv (A : Matrix n n ℝ) (x : n → ℝ) : ℝ := x ⬝ᵥ A *ᵥ x

lemma continuous_qv : Continuous (Function.uncurry (qv (n := n))) := by
  unfold qv Function.uncurry
  fun_prop

variable {A : Matrix n n ℝ} {δ : ℝ}

@[simp] lemma qv_zero (A : Matrix n n ℝ) : qv A 0 = 0 := by simp [qv]

lemma qv_pos (h : A.PosDef) {x} (hx : x ≠ 0) : 0 < qv A x := by
  simpa [qv] using h.dotProduct_mulVec_pos hx

lemma qv_nonneg (h : A.PosSemidef) (x) : 0 ≤ qv A x := by
  simpa [qv] using h.dotProduct_mulVec_nonneg x

lemma qv_iv_pos (h : A.PosDef) {v} (hv : v ≠ 0) : 0 < qv A (iv ℝ v) :=
  qv_pos h ((iv_eq_zero _ _).not.mpr hv)

lemma qv_pull [Fintype m] (P : Matrix n m ℝ) (A : Matrix n n ℝ) (x) :
    qv (Pᵀ * A * P) x = qv A (P *ᵥ x) := by
  rw [qv, qv, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

lemma qv_smul (A : Matrix n n ℝ) (a : ℝ) (x) : qv A (a • x) = a ^ 2 * qv A x := by
  simp [qv, mulVec_smul, sq, mul_assoc]

lemma qv_lower {K : Set (Matrix n n ℝ)} (hK : IsCompact K) (hp : ∀ A ∈ K, A.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ A ∈ K, ∀ x, c * ‖x‖ ^ 2 ≤ qv A x :=
  quad_lower_bound hK qv continuous_qv.continuousOn
    (fun A h _ => qv_pos (hp A h)) (fun A _ => qv_smul A)

lemma finite_qv_bound (h : A.PosDef) (b : ℝ) : {v | qv A (iv ℝ v) ≤ b}.Finite := by
  obtain ⟨c,hc,hb⟩ := qv_lower (K := {A}) isCompact_singleton (by simpa)
  refine (finite_iv_bound (Real.sqrt (b/c))).subset (fun v hv => ?_)
  exact Real.le_sqrt_of_sq_le ((le_div_iff₀' hc).mpr ((hb _ rfl _).trans hv))

/-- A bound on the squared minimum. -/
def ThickForm (δ : ℝ) (A : Matrix n n ℝ) : Prop :=
  ∀ v : n → ℤ, v ≠ 0 → δ ≤ qv A (iv ℝ v)

lemma thickForm_lower {K : Set (Matrix n n ℝ)} (hK : IsCompact K) (hp : ∀ A ∈ K, A.PosDef) :
    ∃ δ, 0 < δ ∧ ∀ A ∈ K, ThickForm δ A := by
  obtain ⟨δ,hδ,h⟩ := qv_lower hK hp
  exact ⟨δ, hδ, fun A hA v hv =>
    (le_mul_of_one_le_right hδ.le (one_le_pow₀ (one_le_iv hv))).trans (h A hA _)⟩

lemma isClosed_thickForm (δ : ℝ) : IsClosed {A : Matrix n n ℝ | ThickForm δ A} := by
  simp only [ThickForm, Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le continuous_const (continuous_qv.comp (continuous_id.prodMk continuous_const))

lemma not_thickForm : ¬ThickForm δ A ↔ ∃ v ≠ 0, qv A (iv ℝ v) < δ := by
  simp [ThickForm]

lemma short_of_not (h : A.PosDef) (ht : ¬ThickForm δ A) :
    ∃ v ≠ 0, qv A (iv ℝ v) < δ ∧ ThickForm (qv A (iv ℝ v)) A := by
  obtain ⟨v,⟨hv,hv'⟩,hm⟩ :=
    Set.exists_min_image {v | v ≠ 0 ∧ qv A (iv ℝ v) < δ} (fun v => qv A (iv ℝ v))
      ((finite_qv_bound h δ).subset (fun _ h => h.2.le)) (not_thickForm.mp ht)
  refine ⟨v, hv, hv', fun w hw => ?_⟩
  rcases lt_or_ge (qv A (iv ℝ w)) δ with hw'|hw'
  · exact hm w ⟨hw,hw'⟩
  · exact hv'.le.trans hw'

variable [DecidableEq n]

lemma ThickForm.pull (ht : ThickForm δ A) {U : Matrix n n ℤ} (hU : IsUnit U) :
    ThickForm δ ((ix ℝ U)ᵀ * A * ix ℝ U) := by
  intro v hv
  rw [qv_pull, ← iv_mulVec]
  exact ht _ (fun e => hv (mulVec_injective_of_isUnit hU (e.trans (mulVec_zero U).symm)))

lemma qv_single (A : Matrix n n ℝ) (i : n) (a : ℝ) :
    qv A (Pi.single i a) = a ^ 2 * A i i := by
  simp [qv, single_dotProduct, mulVec_single]; ring

/-- Put a column into one coordinate by integral determinant-one operations. -/
lemma int_single {v : n → ℤ} (hv : v ≠ 0) :
    ∃ U : Matrix n n ℤ, U.det = 1 ∧ ∃ i a, a ≠ 0 ∧ U *ᵥ v = Pi.single i a := by
  induction v using (measure (fun v : n → ℤ => ∑ i, (v i).natAbs)).wf.induction with
  | h v ih =>
    obtain ⟨j,hj,hmin⟩ := Set.exists_min_image {j | v j ≠ 0} (fun j => (v j).natAbs)
      (Set.toFinite _) (Function.ne_iff.mp hv)
    change v j ≠ 0 at hj
    by_cases h : v = Pi.single j (v j)
    · exact ⟨1, det_one, j, v j, hj, (one_mulVec v).trans h⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    have hij : i ≠ j := by rintro rfl; simp at hi
    have hi' : v i ≠ 0 := by simpa [hij] using hi
    let T := transvection i j (-(v i / v j))
    have ht : T.det = 1 := det_transvection_of_ne _ _ hij _
    have ho (k) (hk : k ≠ i) : (T *ᵥ v) k = v k := by
      simp [T, transvection, add_mulVec, single_mulVec, hk]
    have hd : ((T *ᵥ v) i).natAbs < (v i).natAbs := by
      have he : (T *ᵥ v) i = v i % v j := by
        simp [T, transvection, add_mulVec, single_mulVec, Int.emod_def, mul_comm, sub_eq_add_neg]
      rw [he]
      have hl := Int.emod_nonneg (v i) hj
      exact lt_of_lt_of_le (by have := Int.emod_lt (v i) hj; omega) (hmin i hi')
    have hlt : ∑ k, ((T *ᵥ v) k).natAbs < ∑ k, (v k).natAbs := by
      refine Finset.sum_lt_sum (fun k _ => ?_) ⟨i, Finset.mem_univ _, hd⟩
      by_cases hk : k = i
      · exact hk ▸ hd.le
      · exact le_of_eq (by rw [ho k hk])
    obtain ⟨U,hU,k,a,ha,he⟩ := ih _ hlt (Function.ne_iff.mpr ⟨j, by rw [ho j hij.symm]; exact hj⟩)
    exact ⟨U*T, by simp [hU, ht], k, a, ha, by rwa [← mulVec_mulVec]⟩

lemma pos_pull (h : A.PosDef) {U : Matrix n n ℝ} (hU : IsUnit U) : (Uᵀ * A * U).PosDef := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact h.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hU)

lemma short_diag (h : A.PosDef) {v : n → ℤ} (hv : v ≠ 0) :
    ∃ U : Matrix n n ℤ, IsUnit U ∧
      ∃ i, ((ix ℝ U)ᵀ * A * ix ℝ U) i i ≤ qv A (iv ℝ v) := by
  obtain ⟨U,hU,i,a,ha,he⟩ := int_single hv
  have hu : IsUnit U.det := hU ▸ isUnit_one
  have hu' : IsUnit U⁻¹ :=
    isUnit_nonsing_inv_iff.mpr ((isUnit_iff_isUnit_det _).mpr hu)
  have hv' : U⁻¹ *ᵥ Pi.single i a = v := by rw [← he, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
  refine ⟨U⁻¹, hu', i, ?_⟩
  rw [← hv', iv_mulVec, ← qv_pull, iv_single, qv_single]
  refine le_mul_of_one_le_left (pos_pull h (ix_unit _ hu')).diag_pos.le ?_
  rw [← sq_abs]
  exact one_le_pow₀ (by exact_mod_cast Int.one_le_abs ha)

lemma continuous_inv_at (h : IsUnit A) : ContinuousAt Inv.inv A := by
  apply continuousAt_matrix_inv
  rw [show Ring.inverse = (Inv.inv : ℝ → ℝ) from funext Ring.inverse_eq_inv]
  exact continuousAt_inv₀ ((isUnit_iff_isUnit_det _).mp h).ne_zero

lemma compact_inv_bound (b d : ℝ) :
    IsCompact {A : Matrix n n ℝ | IsUnit A ∧ ‖A⁻¹‖ ≤ b ∧ |A.det| ≤ d} := by
  let K := {B : Matrix n n ℝ | ‖B‖ ≤ b ∧ 1 ≤ d * |B.det|}
  have hK : IsCompact K := by
    simpa [K, Set.ofPred_and, Metric.closedBall] using!
      (isCompact_closedBall (0 : Matrix n n ℝ) b).inter_right
        (isClosed_le (continuous_const (y := (1 : ℝ))) (continuous_const (y := d) |>.mul
          continuous_id.matrix_det.abs))
  have hu (B) (h : B ∈ K) : IsUnit B.det := by
    refine isUnit_iff_ne_zero.mpr (fun e => ?_)
    have := h.2
    norm_num [e] at this
  have hu' (B) (h : B ∈ K) : IsUnit B := (isUnit_iff_isUnit_det _).mpr (hu _ h)
  convert hK.image_of_continuousOn (fun B h =>
    (continuous_inv_at (hu' B h)).continuousWithinAt) using 1
  ext A
  constructor
  · rintro ⟨h,hb,hd⟩
    have ha := (isUnit_iff_isUnit_det _).mp h
    refine ⟨A⁻¹, ⟨hb, ?_⟩, nonsing_inv_nonsing_inv _ ha⟩
    rw [det_nonsing_inv, Ring.inverse_eq_inv, abs_inv, ← div_eq_mul_inv,
      le_div_iff₀ (abs_pos.mpr ha.ne_zero), one_mul]
    exact hd
  · rintro ⟨B,hB,rfl⟩
    refine ⟨isUnit_nonsing_inv_iff.mpr (hu' _ hB), by
      rw [nonsing_inv_nonsing_inv _ (hu _ hB)]; exact hB.1, ?_⟩
    rw [det_nonsing_inv, Ring.inverse_eq_inv, abs_inv, inv_eq_one_div,
      div_le_iff₀ (abs_pos.mpr (hu _ hB).ne_zero)]
    exact hB.2

omit [DecidableEq n] [Fintype n] in
lemma isClosed_symm : IsClosed {A : Matrix n n ℝ | A.IsSymm} :=
  isClosed_eq continuous_id.matrix_transpose continuous_id

omit [DecidableEq n] in
lemma isClosed_psd : IsClosed {A : Matrix n n ℝ | A.PosSemidef} := by
  simp only [posSemidef_iff_dotProduct_mulVec, isHermitian_iff_isSymm, Set.ofPred_and, Set.ofPred_forall]
  exact isClosed_symm.inter (isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop))

lemma compact_posDef (b d : ℝ) :
    IsCompact {A : Matrix n n ℝ | A.PosDef ∧ ‖A⁻¹‖ ≤ b ∧ A.det ≤ d} := by
  convert (compact_inv_bound (n := n) b d).inter_right isClosed_psd using 1
  ext A
  constructor
  · rintro ⟨h,hb,hd⟩
    exact ⟨⟨h.isUnit, hb, by rwa [abs_of_pos h.det_pos]⟩, h.posSemidef⟩
  · rintro ⟨⟨h,hb,hd⟩, hp⟩
    exact ⟨(PosSemidef.posDef_iff_isUnit hp).mpr h, hb, (le_abs_self _).trans hd⟩

universe u

/-- Weak reduction input: in some integral basis the inverse metric
has bounded coefficients in terms of a lower bound for the lattice
minimum and the dimension. -/
class BasisBounds : Prop where
  bound (n : Type u) [Fintype n] [DecidableEq n] {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ A : Matrix n n ℝ, A.PosDef → ThickForm δ A →
      ∃ U : Matrix n n ℤ, IsUnit U ∧ ‖((ix ℝ U)ᵀ * A * ix ℝ U)⁻¹‖ ≤ C

lemma BasisBounds.det_bound [BasisBounds.{u}] (n : Type u) [Fintype n] [DecidableEq n]
    (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Matrix n n ℝ, A.PosDef → ThickForm δ A → A⁻¹.det ≤ C := by
  obtain ⟨C,_,hC⟩ := BasisBounds.bound n hδ
  obtain ⟨b,hb,h⟩ := compact_bound (isCompact_closedBall (0 : Matrix n n ℝ) C)
    continuous_id.matrix_det.continuousOn
  refine ⟨b,hb,fun A ha ht => ?_⟩
  obtain ⟨U,hU,hA⟩ := hC A ha ht
  rw [det_nonsing_inv, ← det_ix_pull _ hU A, ← det_nonsing_inv]
  exact h _ (by simpa)


open scoped MatrixOrder in
lemma pos_factor (h : A.PosDef) : ∃ F, IsUnit F ∧ A = Fᵀ * F := by
  obtain ⟨F,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.posSemidef.nonneg
  exact ⟨F, isUnit_of_mul_isUnit_right h.isUnit, by rw [star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial]⟩

end OAI.NumberTheory.Transcendence.Exponential.Siegel
