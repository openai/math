module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Neutral
public import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Div

/-! # Mild polynomial estimates -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open Polynomial Filter Real

variable {ι : Type} {R : ι → Type} [∀ i, NormedCommRing (R i)]
variable {l : Filter ι}
variable [∀ i, IsUltrametricDist (R i)] [∀ i, NormOneClass (R i)]
variable {A : Type} [CommRing A] {x : ∀ i, R i} (f g : A →+* (∀ i, R i))

omit [∀ i, NormOneClass (R i)] in
lemma mild_monic
    (pw : ∀ i (a : R i) (n : ℕ), ‖a ^ n‖ = ‖a‖ ^ n)
    (hf : ∀ a, Mild l (f a))
    {p : A[X]} (hp : p.Monic) (hx : eval₂ f x p = 0) : Mild l x := by
  rw [hp.as_sum] at hx
  simp only [eval₂_add,eval₂_finsetSum,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X] at hx
  intro r hr
  have t : ∀ᶠ i in l, ∀ j : Fin p.natDegree, ‖f (p.coeff j) i‖ ≤ exp r :=
    eventually_all.mpr fun _ => hf _ r hr
  filter_upwards [t] with i h
  by_contra! gt
  have i1 : 1 ≤ ‖x i‖ := le_of_lt ((one_lt_exp_iff.mpr hr).trans gt)
  have pos : 0 < ‖x i‖ := zero_lt_one.trans_le i1
  have e := congrFun (eq_neg_of_add_eq_zero_left hx) i
  rw [Pi.neg_apply,Finset.sum_apply,Pi.pow_apply] at e
  apply lt_irrefl ‖x i ^ p.natDegree‖
  rw [pw]
  conv_lhs => rw [← pw,e,norm_neg]
  refine Finset.sum_induction _ (fun a => ‖a‖ < ‖x i‖ ^ p.natDegree) ?_ (by simpa using pow_pos pos _) ?_
  · exact fun a b ha hb => (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt ha hb)
  · intro j hj
    rw [Pi.mul_apply,Pi.pow_apply]
    refine (norm_mul_le ..).trans_lt ?_
    rw [pw]
    exact (mul_lt_mul_of_pos_right ((h ⟨j,Finset.mem_range.mp hj⟩).trans_lt gt)
      (pow_pos pos j)).trans_le (by rw [←pow_succ']; exact pow_le_pow_right₀ i1 (Finset.mem_range.mp hj))

lemma mild_eval (hf : ∀ a, Mild l (f a)) (hx : Mild l x) (p : A[X]) :
    Mild l (eval₂ f x p) := by
  induction p using Polynomial.induction_on' with
  | add _ _ ih kh => rw [eval₂_add]; exact ih.add kh
  | monomial => rw [eval₂_monomial]; exact (hf _).mul (hx.pow _)

lemma slight_eval (h : ∀ a, Slight l (f a - g a)) (hx : Mild l x) (p : A[X]) :
    Slight l (eval₂ f x p - eval₂ g x p) := by
  induction p using Polynomial.induction_on' with
  | add _ _ ih kh =>
      rw [eval₂_add,eval₂_add,add_sub_add_comm]
      exact ih.add kh
  | monomial =>
      rw [eval₂_monomial,eval₂_monomial,← sub_mul]
      exact (h _).mul (hx.pow _)

/-- Polynomial gap certificate. -/
lemma gap_cert {p : A[X]} (hp : p ≠ 0) (a : A) :
    ∃ (d : A) (m : ℕ) (q : A[X]), d ≠ 0 ∧ p = (X-C a)^m * (C d + (X-C a)*q) := by
  obtain ⟨r,e,h⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp a
  obtain ⟨q,k⟩ : X-C a ∣ r - C (r.eval a) :=
    dvd_iff_isRoot.mpr (by simp [IsRoot.def])
  refine ⟨_,rootMultiplicity a p,q,mt dvd_iff_isRoot.mpr h, e.trans ?_⟩
  rw [←k]
  rw [add_sub_cancel]

lemma mild_gap (hf : ∀ a, Mild l (f a)) (hx : Mild l x)
    {d a : A} {p q : A[X]} {m : ℕ} (e : p = (X-C a)^m * (C d + (X-C a)*q))
    (hp : Slight l (eval₂ f x p)) (inv : ∃ y, Mild l y ∧ f d * y = 1) :
    ∃ z, Mild l z ∧ Slight l ((x - f a)^m * (1 + (x - f a)*z)) := by
  obtain ⟨y,hy,eq⟩ := inv
  refine ⟨_,(mild_eval f hf hx q).mul hy,?_⟩
  rw [←eq,←mul_assoc _ _ y,←add_mul,←mul_assoc]
  rw [e] at hp
  simp only [eval₂_mul,eval₂_pow,eval₂_sub,eval₂_add,eval₂_X,eval₂_C] at hp
  exact hp.mul hy

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
