module

public import OAI.NumberTheory.Langlands.Near.Row
public import OAI.NumberTheory.Langlands.SenDensity
public import OAI.ArithmeticGeometry.Langlands.PadicAlg.Binomial
public import OAI.ArithmeticGeometry.Langlands.NA.Ultra

/-!
# Approximate powers and estimates
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.Near

open ArithmeticGeometry.Langlands

variable {E : Type} [NormedCommRing E]

lemma tidy_mul {a b : E} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a*b‖ ≤ 1 :=
  (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) ha).trans hb)

lemma gap_mul {a b c : E} {r : ℝ} (h : ‖a-b‖ ≤ r) (hc : ‖c‖ ≤ 1) :
    ‖a*c-b*c‖ ≤ r := by
  rw [← sub_mul]
  exact (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) hc).trans h)

lemma mul_gap {a b c : E} {r : ℝ} (hc : ‖c‖ ≤ 1) (h : ‖a-b‖ ≤ r) :
    ‖c*a-c*b‖ ≤ r := by rw [mul_comm c, mul_comm c]; exact gap_mul h hc

variable [NormOneClass E]

lemma tidy_pow {a : E} (ha : ‖a‖ ≤ 1) (n : ℕ) : ‖a ^ n‖ ≤ 1 :=
  (norm_pow_le ..).trans (pow_le_one₀ (norm_nonneg _) ha)

lemma tidy_prod {ι : Type} (s : Finset ι) (f : ι → E)
    (h : ∀ i ∈ s, ‖f i‖ ≤ 1) : ‖∏ i ∈ s, f i‖ ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    simp only [Finset.forall_mem_insert] at h
    exact tidy_mul h.1 (ih h.2)

variable [IsUltrametricDist E]

lemma prod_gap {ι : Type} (s : Finset ι) (f g : ι → E)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) (hg : ∀ i ∈ s, ‖g i‖ ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ i ∈ s, ‖f i - g i‖ ≤ r) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    simp only [Finset.forall_mem_insert] at hf hg h
    exact NA.sub_trans_le (gap_mul h.1 (tidy_prod _ _ hf.2)) (mul_gap hg.1 (ih hf.2 hg.2 h.2))

variable (p : ℕ) [Fact p.Prime]

abbrev err := (p:ℝ)⁻¹

lemma err_pos : 0 < err p := PadicAlg.inv_pos_real p
lemma err_small : err p < 1 := PadicAlg.pinv_lt_one p

lemma dream [NormedAlgebra ℚ_[p] E] {ι : Type} (s : Finset ι) (f : ι → E)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖(∑ i ∈ s, f i)^p - ∑ i ∈ s, f i^p‖ ≤ err p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [zero_pow (Fact.out (p:=p.Prime)).ne_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    simp only [Finset.forall_mem_insert] at hf
    have h := PadicAlg.norm_add_pow_sub_le p hf.1 (NA.sum_le zero_le_one hf.2)
    rw [one_pow,mul_one] at h
    apply NA.sub_trans_le h
    rw [add_sub_add_left_eq_sub]; exact ih hf.2

open Filter Topology

lemma near_one {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝 1, P t) :
    ∃ z : Cp p, 0 < ‖z‖ ∧ ‖z‖ < 1 ∧ P ‖z‖ := by
  obtain ⟨e, ep, he⟩ := Metric.eventually_nhds_iff.mp h
  obtain ⟨z, lo, hi⟩ := DenselyNormedField.lt_norm_lt (α := Cp p) (max 0 (1-e)) 1
    (le_max_left ..) (max_lt zero_lt_one (sub_lt_self _ ep))
  obtain ⟨pos, low⟩ := max_lt_iff.mp lo
  refine ⟨z,pos,hi,he ?_⟩
  rwa [dist_comm,Real.dist_eq,abs_of_pos (sub_pos.mpr hi),sub_lt_comm]

variable {X : Type}

lemma Row.bound_of_pow {x : Row X (Cp p)} {s : ℝ} (hs : 0 ≤ s)
    (h : ‖x^p‖ ≤ s^p) : ‖x‖ ≤ s := by
  refine Row.bound hs fun t => le_of_pow_le_pow_left₀ (Fact.out (p:=p.Prime)).ne_zero hs ?_
  rw [← norm_pow, ← Row.pow_apply]
  exact (Row.le _ _).trans h

lemma Row.root_gap [Nonempty X] {x y : Row X (Cp p)}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    {s : ℝ} (hs : 0 ≤ s) (he : err p ≤ s^p)
    (h : ‖x^p-y^p‖ ≤ s^p) : ‖x-y‖ ≤ s := by
  have e := PadicAlg.norm_add_pow_sub_le p (NA.sub_le hx hy) hy
  rw [sub_add_cancel, add_comm, ← sub_sub, norm_sub_rev, one_pow, mul_one] at e
  have g := NA.add_le (e.trans he) h
  rw [sub_add_cancel] at g
  exact bound_of_pow p hs g

def Roots (A : Subalgebra (Cp p) (Row X (Cp p))) (r : ℝ) : Prop :=
  ∀ x ∈ A, ‖x‖ ≤ 1 → ∃ y ∈ A, ‖y‖ ≤ 1 ∧ ‖x - y^p‖ ≤ r

end OAI.NumberTheory.Langlands.Near
