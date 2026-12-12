module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Approx.Height
public import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Root test

A sufficient and a necessary test on the evaluation, for a polynomial
to have a root over the given complete field in a small ball.
Their difference is second-order in the radius, uniformly in degree
bounded by d after scaling by the height.

Also proves persistence of a simple root under perturbation with bounded
degree, and local constancy of all-real rootedness on the regular locus
allowing the degree to drop by one. Includes a polynomial test via the
resultant to detect this locus.
-/

@[expose] public section
noncomputable section

open Filter Metric Polynomial
open scoped Topology

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Approx

variable {K : Type*} [NontriviallyNormedField K] {d : ℕ}

lemma pow_difference_bound {x y : K} {R : ℝ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (n : ℕ) :
    ‖x ^ n - y ^ n‖ ≤ n * R ^ (n-1) * ‖x - y‖ := by
  have hR := (norm_nonneg _).trans hx
  rw [← geom_sum₂_mul, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  suffices _ ≤ ∑ _i ∈ Finset.range n, R ^ (n-1) by simpa
  apply norm_sum_le_of_le
  intro i hi
  rw [norm_mul, norm_pow, norm_pow]
  rw [Finset.mem_range] at hi
  calc
    _ ≤ R ^ i * R ^ (n-1-i) := by gcongr
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le (by omega)]

/-- Uniform bounds for evaluation, derivative evaluation, and
difference from linearization. -/
structure RootConstant (d : ℕ) (ξ : K) where
  c : ℝ
  pos : 0 < c
  eval {f : K[X]} (hf : f.natDegree ≤ d) : ‖f.eval ξ‖ ≤ c * f.supNorm
  deriv {f : K[X]} (hf : f.natDegree ≤ d) : ‖(derivative f).eval ξ‖ ≤ c * f.supNorm
  error {f : K[X]} (hf : f.natDegree ≤ d) {R : ℝ} (hR : R ≤ 1)
      {x y : K} (hx : dist x ξ ≤ R) (hy : dist y ξ ≤ R) :
    ‖f.eval x - f.eval y - (derivative f).eval ξ * (x-y)‖ ≤
      c * f.supNorm * R * dist x y

private lemma error_eq (ξ x y : K) {f : K[X]} (hf : f.natDegree ≤ d) :
    f.eval x - f.eval y - (derivative f).eval ξ * (x-y) =
      ∑ i ∈ Finset.range d, (taylor ξ f).coeff (i+2) *
        ((x-ξ) ^ (i+2) - (y-ξ) ^ (i+2)) := by
  have e (x : K) : f.eval x = (taylor ξ f).eval (x-ξ) := by
    rw [taylor_eval, sub_add_cancel]
  have h : (taylor ξ f).natDegree < d+2 := by rw [natDegree_taylor]; omega
  rw [e x, e y, eval_eq_sum_range' h, eval_eq_sum_range' h, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp

lemma nonempty_rootConstant [CompleteSpace K] (d : ℕ) (ξ : K) :
    Nonempty (RootConstant d ξ) := by
  let L := ((toFn (d+1)).comp ((taylor ξ).comp ofVec) :
      Vec d K →ₗ[K] Vec d K).toContinuousLinearMap
  have b {f : K[X]} (hf : f.natDegree ≤ d) (i : ℕ) :
      ‖(taylor ξ f).coeff i‖ ≤ ‖L‖ * f.supNorm := by
    refine ((taylor ξ f).le_supNorm i).trans ?_
    have hl := L.le_opNorm (toFn (d+1) f)
    change ‖toFn _ (taylor ξ (ofVec (toFn _ f)))‖ ≤ _ at hl
    rwa [ofVec_toFn hf, norm_toFn (by simpa), norm_toFn hf] at hl
  let c : ℝ := ∑ i ∈ Finset.range d, ‖L‖ * (i+2 : ℕ)
  obtain ⟨C, hc, hC⟩ : ∃ C > c, ‖L‖ < C := by
    obtain ⟨C,h⟩ := exists_gt (max c ‖L‖)
    exact ⟨C, max_lt_iff.mp h⟩
  refine ⟨C, (norm_nonneg _).trans_lt hC, fun {f} hf ↦ ?_, fun {f} hf ↦ ?_, ?_⟩
  · rw [← taylor_coeff_zero]
    exact (b hf 0).trans (mul_le_mul_of_nonneg_right hC.le f.supNorm_nonneg)
  · rw [← taylor_coeff_one]
    exact (b hf 1).trans (mul_le_mul_of_nonneg_right hC.le f.supNorm_nonneg)
  intro f hf R hR x y hx hy
  have hR0 := dist_nonneg.trans hx
  have hs := f.supNorm_nonneg
  apply le_trans _ (show c * _ * _ * _ ≤ _ by gcongr)
  rw [error_eq ξ x y hf]
  simp only [c, Finset.sum_mul]
  apply norm_sum_le_of_le
  intro i _
  rw [dist_eq_norm] at hx hy
  rw [norm_mul]
  refine (mul_le_mul (b hf _) (pow_difference_bound hx hy _) (norm_nonneg _)
    (by positivity)).trans ?_
  rw [sub_sub_sub_cancel_right, ← dist_eq_norm]
  calc
    _ ≤ ‖L‖ * f.supNorm * ((i+2 : ℕ) * R * dist x y) := by
      gcongr
      exact pow_le_of_le_one hR0 hR (by omega)
    _ = _ := by ring

variable {ξ : K} {f : K[X]} {R : ℝ}

namespace RootConstant

lemma necessary (A : RootConstant d ξ) (hf : f.natDegree ≤ d)
    (hR : R ≤ 1) {x : K} (hx : dist x ξ ≤ R) (h : f.eval x = 0) :
    ‖f.eval ξ‖ ≤ (‖(derivative f).eval ξ‖ + A.c * f.supNorm * R) * R := by
  have hR0 := dist_nonneg.trans hx
  have he := A.error hf hR (x := ξ) (by simpa) hx
  rw [h, sub_zero, dist_comm] at he
  rw [add_comm, add_mul]
  apply (norm_le_norm_sub_add _ _).trans
  apply add_le_add (he.trans <| mul_le_mul_of_nonneg_left hx
    (mul_nonneg (mul_nonneg A.pos.le f.supNorm_nonneg) hR0))
  rw [norm_mul, ← dist_eq_norm, dist_comm]
  gcongr

lemma sufficient [CompleteSpace K] (A : RootConstant d ξ) (hf : f.natDegree ≤ d)
    (hR0 : 0 ≤ R) (hR : R ≤ 1)
    (h : ‖f.eval ξ‖ < (‖(derivative f).eval ξ‖ - A.c * f.supNorm * R) * R) :
    ∃ x, dist x ξ ≤ R ∧ f.eval x = 0 := by
  let a := (derivative f).eval ξ
  let c : NNReal := ⟨_, mul_nonneg (mul_nonneg A.pos.le f.supNorm_nonneg) hR0⟩
  have ha : a ≠ 0 := by
    have : 0 < ‖a‖ - c :=
      pos_of_mul_pos_left ((norm_nonneg _).trans_lt h) hR0
    exact norm_pos_iff.mp (c.coe_nonneg.trans_lt (sub_pos.mp this))
  let L := a • ContinuousLinearMap.id K K
  have hL : ApproximatesLinearOn (fun x ↦ f.eval x) L (closedBall ξ R) c := by
    intro x hx y hy
    rw [← dist_eq_norm x y]
    exact A.error hf hR hx hy
  let L' : L.NonlinearRightInverse :=
    ⟨fun x ↦ a⁻¹ * x, ⟨‖a‖⁻¹, by positivity⟩,
      fun x ↦ by rw [norm_mul, norm_inv]; exact le_rfl, fun x ↦ by simp [L, ha]⟩
  apply hL.surjOn_closedBall_of_nonlinearRightInverse L' hR0 (Set.Subset.refl _)
  rw [mem_closedBall, dist_zero_left]
  change ‖f.eval ξ‖ ≤ (‖a‖⁻¹⁻¹ - c) * R
  rw [inv_inv]
  exact h.le

/-- Root distance controls the evaluation; the same is true for a distance
truncated from above at one. -/
lemma eval_le (A : RootConstant d ξ) (hf : f.natDegree ≤ d) {D : ℝ}
    (hD : 1 ≤ D ∨ ∃ x, dist ξ x ≤ D ∧ f.eval x = 0) :
    ‖f.eval ξ‖ ≤ (2 * A.c) * f.supNorm * D := by
  have hc := A.pos
  have hs := f.supNorm_nonneg
  rw [mul_assoc 2 A.c, two_mul]
  by_cases h : 1 ≤ D
  · exact (A.eval hf).trans ((le_add_of_nonneg_right (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) h))
  obtain ⟨x, hx, h0⟩ := hD.resolve_left h
  rw [dist_comm] at hx
  have hD' := (lt_of_not_ge h).le
  exact (A.necessary hf hD' hx h0).trans (mul_le_mul_of_nonneg_right
    (add_le_add (A.deriv hf) (mul_le_of_le_one_right (by positivity) hD'))
    (dist_nonneg.trans hx))

end RootConstant

/-! ## Persistence of simple roots -/

lemma continuous_ofVec_comp [CompleteSpace K] (d : ℕ) (L : K[X] →ₗ[K] K) :
    Continuous (fun v : Vec d K ↦ L (ofVec v)) :=
  (L.comp ofVec).continuous_of_finiteDimensional

section
variable [CompleteSpace K] {v : Vec d K}

lemma persists (hr : (ofVec v).eval ξ = 0) (hs : (derivative (ofVec v)).eval ξ ≠ 0)
    {U : Set K} (hU : U ∈ 𝓝 ξ) :
    ∀ᶠ w in 𝓝 v, ∃ x ∈ U, (ofVec w).eval x = 0 := by
  obtain ⟨A⟩ := nonempty_rootConstant d ξ
  obtain ⟨r, hr0, hU⟩ := nhds_basis_closedBall.mem_iff.mp hU
  obtain ⟨s, hs0, hs⟩ := exists_pos_mul_lt (norm_pos_iff.mpr hs) (A.c * ‖v‖)
  let R := min (min 1 r) s
  have hR : 0 < R := by unfold R; positivity
  have he : ∀ᶠ w in 𝓝 v, ‖(ofVec w).eval ξ‖ <
      (‖(derivative (ofVec w)).eval ξ‖ - A.c * ‖w‖ * R) * R := by
    apply (isOpen_lt _ _).mem_nhds
    · rw [Set.mem_ofPred_eq, hr, norm_zero]
      refine mul_pos (sub_pos.mpr (lt_of_le_of_lt ?_ hs)) hR
      exact mul_le_mul_of_nonneg_left (min_le_right ..) (mul_nonneg A.pos.le (norm_nonneg _))
    · exact (continuous_ofVec_comp d (leval ξ)).norm
    · exact (((continuous_ofVec_comp d ((leval ξ).comp derivative)).norm).sub
        ((continuous_const.mul continuous_norm).mul continuous_const)).mul continuous_const
  filter_upwards [he] with w hw
  obtain ⟨x,hx,hx0⟩ := A.sufficient (natDegree_ofVec_le w) hR.le
    ((min_le_left ..).trans (min_le_left ..)) (by simpa)
  exact ⟨x,hU (hx.trans ((min_le_left ..).trans (min_le_right ..))), hx0⟩

lemma persists_of_separable (h : (ofVec v).Separable) (hr : (ofVec v).eval ξ = 0)
    {U : Set K} (hU : U ∈ 𝓝 ξ) :
    ∀ᶠ w in 𝓝 v, ∃ x ∈ U, (ofVec w).eval x = 0 := by
  refine persists hr (fun h0 ↦ ?_) hU
  simpa [hr, h0] using IsCoprime.map h (evalRingHom ξ)

end

lemma splits_of_many_roots {F : Type*} [Field F] {g : F[X]} (h : g.natDegree ≤ g.roots.card + 1) :
    g.Splits := by
  by_cases hg : g = 0
  · subst g; exact Splits.zero
  obtain ⟨f, hf⟩ := prod_multiset_X_sub_C_dvd g
  rw [hf] at hg ⊢
  conv_lhs at h => rw [hf, natDegree_mul (left_ne_zero_of_mul hg) (right_ne_zero_of_mul hg),
    natDegree_multiset_prod_X_sub_C_eq_card]
  refine .mul (.multisetProd ?_)
    (.of_degree_le_one (degree_le_of_natDegree_le (show f.natDegree ≤ 1 by omega)))
  intro p hp
  obtain ⟨x, -, rfl⟩ := Multiset.mem_map.mp hp
  exact Splits.X_sub_C _

lemma splits_persists [CompleteSpace K] {v : Vec d K} (h : (ofVec v).Splits)
    (hs : (ofVec v).Separable) (hd : d ≤ (ofVec v).natDegree + 1) :
    ∀ᶠ w in 𝓝 v, (ofVec w).Splits := by
  classical
  let s := (ofVec v).roots.toFinset
  have he : ∀ᶠ w in 𝓝 v, ∀ x : s, ∃ y : K,
      (∀ z : s, x ≠ z → dist y x < dist y z) ∧ (ofVec w).eval y = 0 := by
    rw [eventually_all]
    intro x
    apply persists_of_separable hs (ξ := (x : K))
      (U := {y | ∀ z : s, x ≠ z → dist y x < dist y z})
    · exact (mem_roots'.mp (Multiset.mem_toFinset.mp x.property)).2
    · refine eventually_all.mpr fun z ↦ eventually_all.mpr fun hne ↦ ?_
      exact (isOpen_lt (continuous_id.dist continuous_const)
        (continuous_id.dist continuous_const)).mem_nhds
          (by simp [show (x : K) ≠ z from fun e ↦ hne (Subtype.ext e)])
  filter_upwards [he] with w hw
  choose y hy hy0 using hw
  by_cases hw0 : ofVec w = 0
  · rw [hw0]; exact Splits.zero
  have hcard : s.card ≤ (ofVec w).roots.toFinset.card := by
    rw [← Finset.card_attach]
    apply Finset.card_le_card_of_injOn y
    · exact fun x _ ↦ Multiset.mem_toFinset.mpr ((mem_roots hw0).mpr (hy0 x))
    · intro x _ z _ heq
      by_contra hne
      exact (hy x z hne).asymm (by rw [heq]; exact hy z x (Ne.symm hne))
  rw [h.natDegree_eq_card_roots, ← Multiset.toFinset_card_of_nodup (nodup_roots hs)] at hd
  exact splits_of_many_roots ((natDegree_ofVec_le w).trans
    (hd.trans (Nat.succ_le_succ (hcard.trans (Multiset.toFinset_card_le _)))))

/-- On the simple locus of degree at least d-1 the all-real criterion is locally constant. -/
lemma eventually_splits_iff {v : Vec d ℝ} (hs : (ofVec v).Separable)
    (hd : d ≤ (ofVec v).natDegree + 1) :
    ∀ᶠ w in 𝓝 v, (ofVec w).Splits ↔ (ofVec v).Splits := by
  by_cases hv : (ofVec v).Splits
  · exact (splits_persists hv hs hd).mono fun _ hw ↦ iff_of_true hw hv
  let e := Complex.ofRealHom
  obtain ⟨x, hx, hxe⟩ : ∃ x ∈ ((ofVec v).map e).roots, x ∉ e.range := by
    by_contra! h
    exact hv (Splits.of_splits_map e (IsAlgClosed.splits _) h)
  rw [map_ofVec] at hx
  let g : Vec d ℝ → Vec d ℂ := fun w i ↦ w i
  have hg : Continuous g :=
    continuous_pi fun i ↦ Complex.continuous_ofReal.comp (continuous_apply i)
  have hsep : (ofVec (g v)).Separable := by
    have h := hs.map (f := e)
    rwa [map_ofVec] at h
  have hU : (Set.range e)ᶜ ∈ 𝓝 x :=
    Complex.isometry_ofReal.isClosedEmbedding.isClosed_range.isOpen_compl.mem_nhds hxe
  have hv0 : v ≠ 0 := mt ofVec_eq_zero.mpr hs.ne_zero
  filter_upwards [(hg.tendsto v).eventually
    (persists_of_separable hsep (mem_roots'.mp hx).2 hU), eventually_ne_nhds hv0] with w hw hw0
  refine iff_of_false (fun hs ↦ ?_) hv
  obtain ⟨y,hy,hy0⟩ := hw
  have h : y ∈ ((ofVec w).map e).roots := by
    refine (mem_roots (Polynomial.map_ne_zero (mt ofVec_eq_zero.mp hw0))).mpr ?_
    rw [map_ofVec]
    exact hy0
  rw [hs.roots_map] at h
  obtain ⟨a,-,ha⟩ := Multiset.mem_map.mp h
  exact hy ⟨a,ha⟩

/-! ## A separability test allowing limit roots at infinity -/

def secondPartial (d : ℕ) (f : ℝ[X]) := C (d : ℝ) * f - X * derivative f

/-- Resultant of the two partial derivatives of the homogenization,
setting the homogenizing variable to 1. We use this in place of a
discriminant test. The resultant is a polynomial function even when
the degree drops. -/
@[no_expose] def sepTest (d : ℕ) (f : ℝ[X]) : ℝ :=
  resultant (derivative f) (secondPartial d f) (d-1) (d-1)

lemma coeff_secondPartial (d : ℕ) (f : ℝ[X]) (i : ℕ) :
    (secondPartial d f).coeff i = (d-i : ℝ) * f.coeff i := by
  rw [secondPartial, coeff_sub, coeff_C_mul]
  cases i with
  | zero => simp
  | succ i =>
    rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]
    ring

private lemma resultant_not_zero {f g : ℝ[X]} {n : ℕ} (hf : f.natDegree ≤ n)
    (hg : g.natDegree ≤ n) (h : f.coeff n ≠ 0 ∨ g.coeff n ≠ 0) :
    resultant f g n n ≠ 0 ↔ IsCoprime f g := by
  wlog hf0 : f.coeff n ≠ 0 generalizing f g
  · rw [resultant_comm, mul_ne_zero_iff, and_iff_right (by positivity),
      this hg hf h.symm (h.resolve_left hf0), isCoprime_comm]
  have hn := natDegree_eq_of_le_of_coeff_ne_zero hf hf0
  have hfz : f ≠ 0 := by rintro rfl; simp at hf0
  have hr := resultant_add_right_deg f g f.natDegree g.natDegree (n-g.natDegree) le_rfl
  rw [Nat.add_sub_of_le hg] at hr
  conv_lhs => lhs; congr; skip; skip; rw [← hn]
  rw [hr, mul_ne_zero_iff, and_iff_right (pow_ne_zero _ (by rwa [hn])),
    Ne, resultant_eq_zero_iff, and_iff_right (Or.inl hfz), not_not]

lemma sepTest_ne_zero_iff (hd : 0 < d) {f : ℝ[X]} (hf : f.natDegree ≤ d)
    (hg : f.coeff d ≠ 0 ∨ f.coeff (d-1) ≠ 0) :
    sepTest d f ≠ 0 ↔ f.Separable := by
  have h₁ : (derivative f).natDegree ≤ d-1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  have h₂ : (secondPartial d f).natDegree ≤ d-1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_secondPartial]
    by_cases h : i = d
    · simp [h]
    rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  have h₃ : (derivative f).coeff (d-1) ≠ 0 ∨ (secondPartial d f).coeff (d-1) ≠ 0 := by
    rcases hg with h|h
    · left; rw [coeff_derivative, Nat.sub_add_cancel hd]; exact mul_ne_zero h (by positivity)
    · right; simpa [coeff_secondPartial, Nat.cast_sub (show 1 ≤ d from hd)] using h
  rw [sepTest, resultant_not_zero h₁ h₂ h₃, secondPartial, sub_eq_add_neg, ← neg_mul,
    Separable, isCoprime_comm (x := f), ← isCoprime_mul_unit_left_right
      (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (show (d : ℝ) ≠ 0 by positivity))) (derivative f) f]
  exact ⟨IsCoprime.of_add_mul_right_right, fun h ↦ h.add_mul_right_right _⟩

lemma sepTest_det (d : ℕ) :
    ∃ L : ℝ[X] →ₗ[ℝ] Matrix (Fin ((d-1)+(d-1))) (Fin ((d-1)+(d-1))) ℝ,
      ∀ f, sepTest d f = (L f).det := by
  refine ⟨⟨⟨fun f ↦ sylvester (derivative f) (secondPartial d f) _ _, ?_⟩, ?_⟩, fun _ ↦ rfl⟩
  · intro f g
    ext i j
    induction j using Fin.addCases <;>
      simp only [Matrix.add_apply, sylvester, Matrix.of_apply, Fin.addCases_left,
        Fin.addCases_right, map_add, coeff_add, coeff_secondPartial, mul_add] <;>
      split_ifs <;> simp
  · intro a f
    ext i j
    induction j using Fin.addCases <;>
      simp only [Matrix.smul_apply, sylvester, Matrix.of_apply,
        Fin.addCases_left, Fin.addCases_right] <;>
      simp [coeff_secondPartial, smul_eq_mul, mul_left_comm a]

lemma continuous_sepTest (d : ℕ) : Continuous (fun v : Vec d ℝ ↦ sepTest d (ofVec v)) := by
  obtain ⟨L,hL⟩ := sepTest_det d
  simp only [hL]
  exact (L.comp ofVec).continuous_of_finiteDimensional.matrix_det

def Regular (d : ℕ) (f : ℝ[X]) : Prop :=
  (f.coeff d ≠ 0 ∨ f.coeff (d-1) ≠ 0) ∧ sepTest d f ≠ 0

lemma Regular.separable (hd : 0 < d) {f : ℝ[X]} (h : Regular d f) (hf : f.natDegree ≤ d) :
    f.Separable := (sepTest_ne_zero_iff hd hf h.1).mp h.2

lemma Regular.lower {f : ℝ[X]} (h : Regular d f) : d ≤ f.natDegree + 1 := by
  by_contra! he
  rcases h.1 with h' | h' <;> exact h' (coeff_eq_zero_of_natDegree_lt (by omega))

lemma splits_iff_on_connected (hd : 0 < d) {U : Set (Vec d ℝ)} (hU : IsPreconnected U)
    (hreg : ∀ v ∈ U, Regular d (ofVec v))
    {v w} (hv : v ∈ U) (hw : w ∈ U) :
    (ofVec v).Splits ↔ (ofVec w).Splits := by
  classical
  let P (v : Vec d ℝ) := decide (ofVec v).Splits
  have hP : ContinuousOn P U := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    apply (continuousAt_const (y := P x)).congr_of_eventuallyEq
    have h := hreg x hx
    filter_upwards [eventually_splits_iff (h.separable hd (natDegree_ofVec_le x)) h.lower]
      with y hy
    simp [P, hy]
  simpa [P] using hU.constant hP hv hw

end OAI.NumberTheory.Transcendence.CurvePeriods.Approx
