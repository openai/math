module
public import OAI.NumberTheory.StrongArtin.Marked.Law
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Root mean square and product laws for finite averages. -/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.StrongArtin.Marked.Law

open Finset
open scoped ComplexConjugate

variable {X Y : Type*} (μ : Law X)

section
variable {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

def rms (f : X → E) : ℝ := Real.sqrt (μ.avg (fun x => ‖f x‖ ^ 2))

lemma rms_nonneg (f : X → E) : 0 ≤ μ.rms f := Real.sqrt_nonneg _

@[simp]
lemma sq_rms (f : X → E) : μ.rms f ^ 2 = μ.avg (fun x => ‖f x‖ ^ 2) :=
  Real.sq_sqrt (μ.avg_nonneg fun _ _ => sq_nonneg _)

@[simp]
lemma rms_const (c : E) : μ.rms (fun _ => c) = ‖c‖ := by simp [rms]

lemma rms_mono {f : X → E} {g : X → F}
    (h : ∀ x ∈ μ.support, ‖f x‖ ≤ ‖g x‖) : μ.rms f ≤ μ.rms g :=
  Real.sqrt_le_sqrt (μ.avg_mono fun x hx => pow_le_pow_left₀ (norm_nonneg _) (h x hx) _)

lemma rms_congr {f g : X → E}
    (h : ∀ x ∈ μ.support, f x = g x) : μ.rms f = μ.rms g := by
  unfold rms
  exact congrArg _ (μ.avg_congr fun x hx => by rw [h x hx])

lemma rms_le {f : X → E} {c : ℝ}
    (h : ∀ x ∈ μ.support, ‖f x‖ ≤ c) : μ.rms f ≤ c := by
  obtain ⟨x,hx⟩ := μ.support_nonempty
  have hc := le_trans (norm_nonneg _) (h x hx)
  calc
    _ ≤ μ.rms (fun _ => c) := μ.rms_mono (by simpa [abs_of_nonneg hc])
    _ = _ := by simp [hc]

lemma norm_avg_le_rms [NormedSpace ℝ E] (f : X → E) :
    ‖μ.avg f‖ ≤ μ.rms f := Real.le_sqrt_of_sq_le (μ.sq_norm_avg_le f)

lemma avg_mul_le_rms (f : X → E) (g : X → F) :
    μ.avg (fun x => ‖f x‖ * ‖g x‖) ≤ μ.rms f * μ.rms g := by
  apply le_of_sq_le_sq _ (mul_nonneg (rms_nonneg ..) (rms_nonneg ..))
  rw [mul_pow, sq_rms, sq_rms]
  exact μ.cs _ _

lemma rms_add (f g : X → E) :
    μ.rms (fun x => f x + g x) ≤ μ.rms f + μ.rms g := by
  apply le_of_sq_le_sq _ (add_nonneg (rms_nonneg ..) (rms_nonneg ..))
  rw [sq_rms, add_sq, sq_rms, sq_rms, mul_assoc]
  calc
    _ ≤ μ.avg (fun x => (‖f x‖ + ‖g x‖) ^ 2) :=
      μ.avg_mono (fun _ _ => pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ..) 2)
    _ ≤ _ := by
      simp only [add_sq, mul_assoc, avg_add, avg_const_mul]
      gcongr
      exact μ.avg_mul_le_rms ..

lemma rms_sum (s : Finset Y) (f : Y → X → E) :
    μ.rms (fun x => ∑ i ∈ s, f i x) ≤ ∑ i ∈ s, μ.rms (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (μ.rms_add ..).trans (by gcongr)

@[simp] lemma rms_neg (f : X → E) : μ.rms (fun x => - f x) = μ.rms f := by simp [rms]

@[simp]
lemma rms_smul {K : Type*} [NormedField K] [NormedSpace K E] (c : K) (f : X → E) :
    μ.rms (fun x => c • f x) = ‖c‖ * μ.rms f := by
  simp [rms, norm_smul, mul_pow, Real.sqrt_mul (sq_nonneg _)]

@[simp]
lemma rms_norm (f : X → E) : μ.rms (fun x => ‖f x‖) = μ.rms f := by simp [rms]

@[simp]
lemma rms_conj (f : X → ℂ) : μ.rms (fun x => conj (f x)) = μ.rms f := by simp [rms]

lemma avg_mul_le_rms_complex (f g : X → ℂ) :
    ‖μ.avg (fun x => f x * g x)‖ ≤ μ.rms f * μ.rms g := by
  refine (μ.norm_avg_le _).trans ?_
  simpa using μ.avg_mul_le_rms f g

lemma avg_conj_mul_self (f : X → ℂ) :
    μ.avg (fun x => conj (f x) * f x) = (μ.rms f : ℂ) ^ 2 := by
  rw [← Complex.ofReal_pow, sq_rms, ← avg_ofReal]
  simp [Complex.conj_mul']

lemma rms_avg [NormedSpace ℝ E] (ν : Law Y) (f : Y → X → E) :
    μ.rms (fun x => ν.avg (fun y => f y x)) ≤ ν.avg (fun y => μ.rms (f y)) := by
  rw [avg]
  refine (μ.rms_sum _ (fun y x => ν.weight y • f y x)).trans ?_
  simp [abs_of_nonneg (ν.weight_nonneg _)]

@[simp]
lemma rms_map (φ : X → Y) (f : Y → E) :
    (μ.map φ).rms f = μ.rms (fun x => f (φ x)) := by simp [rms]

@[simp]
lemma rms_bind (ν : X → Law Y) (f : Y → E) :
    (μ.bind ν).rms f = μ.rms (fun x => (ν x).rms f) := by
  rw [rms, avg_bind, rms]
  simp

@[simp]
lemma rms_prod (ν : Law Y) (f : X × Y → E) :
    (μ.prod ν).rms f = μ.rms (fun x => ν.rms (fun y => f (x,y))) := by simp [prod]
end

lemma rms_pos {E : Type*} [NormedAddCommGroup E] (f : X → E) :
    0 < μ.rms f ↔ ∃ x ∈ μ.support, f x ≠ 0 := by
  rw [rms, Real.sqrt_pos, avg_pos_iff _ (fun _ _ => sq_nonneg _)]
  simp [sq_pos_iff]

lemma rms_eq_zero {E : Type*} [NormedAddCommGroup E] (f : X → E) :
    μ.rms f = 0 ↔ ∀ x ∈ μ.support, f x = 0 := by
  rw [le_antisymm_iff, and_iff_left (rms_nonneg ..), ← not_lt, rms_pos]
  simp

section
variable {μ ν : Law X} {c : ℝ}

/-- μ dominated by c times ν. -/
def Dom (μ : Law X) (c : ℝ) (ν : Law X) : Prop :=
  ∀ x, μ.weight x ≤ c * ν.weight x

lemma Dom.support (h : μ.Dom c ν) : μ.support ⊆ ν.support := by
  intro x hx
  by_contra hn
  have := (μ.weight_pos hx).trans_le (h x)
  rw [ν.weight_eq_zero hn, mul_zero] at this
  exact lt_irrefl _ this

lemma Dom.avg (h : μ.Dom c ν) {f} (hf : ∀ x ∈ ν.support, 0 ≤ f x) :
    μ.avg f ≤ c * ν.avg f := by
  rw [avg_eq_sum _ _ _ h.support, Law.avg, mul_sum]
  refine sum_le_sum fun x hx => ?_
  simp only [smul_eq_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h x) (hf x hx)

lemma Dom.ge_one (h : μ.Dom c ν) : 1 ≤ c := by simpa using h.avg (fun _ _ => zero_le_one)

lemma Dom.rms {E : Type*} [SeminormedAddCommGroup E] (h : μ.Dom c ν) (f : X → E) :
    μ.rms f ≤ Real.sqrt c * ν.rms f := by
  rw [Law.rms, Law.rms, ← Real.sqrt_mul (zero_le_one.trans h.ge_one)]
  exact Real.sqrt_le_sqrt (h.avg (fun _ _ => sq_nonneg _))

lemma Dom.mass (h : μ.Dom c ν) (p : X → Prop) :
    μ.mass p ≤ c * ν.mass p :=
  h.avg (by intros; split <;> simp)

lemma Dom.map (h : μ.Dom c ν) (f : X → Y) : (μ.map f).Dom c (ν.map f) := by
  intro y
  simp only [← mass_single, mass_map]
  exact h.mass _

lemma dom_cond (p : X → Prop) (h : 0 < μ.mass p) :
    (μ.cond p h).Dom (μ.mass p)⁻¹ μ := by
  classical
  intro x
  rw [cond, weight_ofFinset]
  split
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    split
    · exact le_rfl
    · exact μ.weight_nonneg x
  · exact mul_nonneg (by positivity) (μ.weight_nonneg _)

end

section Product

open scoped Classical

variable {I : Type*} [Fintype I] {A : I → Type*} (ν : ∀ i, Law (A i))

def pi : Law (∀ i, A i) :=
  ofFinset (Fintype.piFinset fun i => (ν i).support)
    (fun x => ∏ i, (ν i).weight (x i))
    (fun _ _ => prod_nonneg fun i _ => (ν i).weight_nonneg _)
    (by rw [← prod_univ_sum]; simp)

lemma mem_support_pi {x : ∀ i, A i} :
    x ∈ (pi ν).support ↔ ∀ i, x i ∈ (ν i).support := by
  rw [pi, mem_support_ofFinset, Fintype.mem_piFinset]
  exact and_iff_left_of_imp fun h => prod_pos (fun i _ => (ν i).weight_pos (h i))

lemma weight_pi (x : ∀ i, A i) :
    (pi ν).weight x = ∏ i, (ν i).weight (x i) := by
  rw [pi, weight_ofFinset]
  split
  · rfl
  · rename_i h
    rw [Fintype.mem_piFinset, not_forall] at h
    obtain ⟨i,hi⟩ := h
    exact (prod_eq_zero (mem_univ i) ((ν i).weight_eq_zero hi)).symm

lemma avg_pi_prod {R : Type*} [CommRing R] [Algebra ℝ R]
    (f : ∀ i, A i → R) :
    (pi ν).avg (fun x => ∏ i, f i (x i)) = ∏ i, (ν i).avg (f i) := by
  rw [pi, avg_ofFinset]
  simp only [avg, Algebra.smul_def, map_prod, prod_univ_sum, prod_mul_distrib]

lemma rms_pi_prod {R : Type*} [NormedField R]
    (f : ∀ i, A i → R) :
    (pi ν).rms (fun x => ∏ i, f i (x i)) = ∏ i, (ν i).rms (f i) := by
  apply (sq_eq_sq₀ (rms_nonneg ..) (prod_nonneg fun _ _ => rms_nonneg ..)).mp
  simp_rw [← prod_pow, sq_rms, norm_prod, ← prod_pow]
  exact avg_pi_prod _ (fun i x => ‖f i x‖ ^ 2)

lemma eq_pi (μ : Law (∀ i, A i))
    (h : ∀ f : ∀ i, A i → ℝ, μ.avg (fun x => ∏ i, f i (x i)) = ∏ i, (ν i).avg (f i)) :
    μ = pi ν := by
  ext x
  rw [weight_pi]
  simp_rw [← mass_single, mass]
  rw [← h (fun i a => if a = x i then 1 else 0)]
  apply avg_congr
  intro y _
  by_cases hy : y = x
  · simp [hy]
  · obtain ⟨i,hi⟩ : ∃ i, y i ≠ x i := not_forall.mp (fun he => hy (funext he))
    rw [ite_eq_right hy]
    exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm

lemma pi_map {B : I → Type*} (f : ∀ i, A i → B i) :
    (pi ν).map (fun x i => f i (x i)) = pi (fun i => (ν i).map (f i)) := by
  apply eq_pi
  intro g
  simp_rw [avg_map]
  exact avg_pi_prod _ (fun i a => g i (f i a))

lemma pi_resample (i : I) [DecidableEq I] :
    (pi ν).bind (fun x => (ν i).map (Function.update x i)) = pi ν := by
  refine eq_pi _ _ (fun f => ?_)
  simp only [avg_bind, avg_map]
  let g := Function.update f i (fun _ => (ν i).avg (f i))
  refine Eq.trans ?_ ((avg_pi_prod ν g).trans ?_)
  · refine avg_congr _ (fun x _ => ?_)
    rw [← mul_prod_erase _ _ (mem_univ i)]
    rw [show g i (x i) = (ν i).avg (f i) by simp [g], ← avg_mul_const]
    refine avg_congr _ (fun y _ => ?_)
    rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by simp [g, (mem_erase.mp hj).1]
  · refine prod_congr rfl fun j _ => ?_
    by_cases h : j = i
    · subst j; simp [g]
    · simp [g,h]

lemma avg_pi_resample [DecidableEq I] {R : Type*} [AddCommGroup R] [Module ℝ R]
    (i : I) (f : (∀ i, A i) → R) :
    (pi ν).avg f = (pi ν).avg
      (fun x => (ν i).avg (fun a => f (Function.update x i a))) := by
  conv_lhs => rw [← pi_resample ν i]
  simp

lemma avg_pi_eval {R : Type*} [AddCommGroup R] [Module ℝ R]
    (i : I) (f : A i → R) :
    (pi ν).avg (fun x => f (x i)) = (ν i).avg f := by
  rw [avg_pi_resample ν i]; simp

end Product
end OAI.NumberTheory.StrongArtin.Marked.Law
