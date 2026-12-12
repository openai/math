module

public import Mathlib.Analysis.Normed.Ring.Ultra
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Correcting approximate representations

In a complete ultrametric algebra, a uniformly approximate representation
of a finite group (cardinality of norm 1) corrects to a representation.
We use a Newton-type averaging step to square the error, and iterate.

Here uniformly approximate means: values of norm ≤1, exact at the identity,
and multiplicative up to error <1.
-/

namespace OAI.NumberTheory.Transcendence.MumfordTate.J.Jordan

noncomputable section

variable {G A : Type*} [Group G] [NormedRing A]
variable (K : Type*) [NontriviallyNormedField K] [NormedAlgebra K A]

private def err (f : G → A) (x y : G) := f (x * y) - f x * f y

section
variable [Fintype G]

private def avg : (G → A) →+ A where
  toFun f := (Fintype.card G : K)⁻¹ • ∑ z, f z
  map_zero' := by simp
  map_add' := by simp [Finset.sum_add_distrib]

omit [Group G] in
private lemma avg_apply (f : G → A) :
    avg K f = (Fintype.card G : K)⁻¹ • ∑ z, f z := rfl

private def Δ (f : G → A) (x : G) : A :=
  avg K (fun z => err f x z * f z⁻¹)

private lemma Δ_mul (f : G → A) (x y : G) :
    Δ K f x * f y =
    avg K (fun z => err f x (y * z) * f (y * z)⁻¹ * f y) := by
  rw [Δ, avg_apply, avg_apply, smul_mul_assoc, Finset.sum_mul]
  congr 1
  exact (Equiv.sum_comp (Equiv.mulLeft y) (fun z => err f x z * f z⁻¹ * f y)).symm

private lemma mul_Δ (f : G → A) (x y : G) :
    f x * Δ K f y = avg K (fun z => f x * (err f y z * f z⁻¹)) := by
  rw [Δ, avg_apply, avg_apply, mul_smul_comm, Finset.mul_sum]

variable (hc : ‖(Fintype.card G : K)‖ = 1)
include hc

omit [Group G] in
private lemma avg_const (x : A) : avg K (fun _ : G => x) = x := by
  rw [avg_apply, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul K, inv_smul_smul₀]
  exact norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)

/-- The quadratic cancellation in correcting by the average. -/
private lemma err_new (f : G → A) (h1 : f 1 = 1) (x y : G) :
    err (f + Δ K f) x y =
    avg K (fun z =>
      err f x y * err f z z⁻¹ + err f x (y * z) * err f (y * z)⁻¹ y)
      - Δ K f x * Δ K f y := by
  have e : err (f + Δ K f) x y =
      err f x y + Δ K f (x * y) - f x * Δ K f y - Δ K f x * f y
        - Δ K f x * Δ K f y := by
    simp only [err, Pi.add_apply, add_mul, mul_add]
    abel
  rw [e]
  congr 1
  nth_rw 1 [← avg_const K hc (err f x y)]
  rw [Δ_mul, mul_Δ, Δ, ← map_add, ← map_sub, ← map_sub]
  congr 1
  funext z
  have h : (y * z)⁻¹ * y = z⁻¹ := by simp
  simp only [Pi.add_apply, Pi.sub_apply, err, mul_assoc, mul_inv_cancel, h1, h,
    sub_mul, mul_sub, mul_one]
  abel

variable [IsUltrametricDist A]

private lemma avg_bound {b : ℝ} {f : G → A} (h : ∀ x, ‖f x‖ ≤ b) :
    ‖avg K f‖ ≤ b := by
  rw [avg_apply, norm_smul, norm_inv, hc, inv_one, one_mul]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    ((norm_nonneg _).trans (h 1)) (fun x _ => h x)

private structure Approx (f : G → A) (ε : ℝ) : Prop where
  one : f 1 = 1
  bound (x) : ‖f x‖ ≤ 1
  small (x y) : ‖err f x y‖ ≤ ε

private lemma Approx.delta {ε : ℝ} {f : G → A} (h : Approx f ε) (x : G) :
    ‖Δ K f x‖ ≤ ε :=
  avg_bound K hc (fun _ => (norm_mul_le ..).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (h.bound _)).trans (h.small _ _)))

private lemma Approx.step {ε : ℝ} {f : G → A} (h : Approx f ε) (hε : ε ≤ 1) :
    Approx (f + Δ K f) (ε ^ 2) where
  one := by simp [Δ, err, h.one, avg_apply]
  bound x := (IsUltrametricDist.norm_add_le_max ..).trans
    (max_le (h.bound x) ((h.delta K hc x).trans hε))
  small x y := by
    have aux {a b : A} (ha : ‖a‖ ≤ ε) (hb : ‖b‖ ≤ ε) :
        ‖a * b‖ ≤ ε ^ 2 := by
      rw [pow_two]
      exact (norm_mul_le ..).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))
    rw [err_new K hc f h.one, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_)
    · apply avg_bound K hc
      intro z
      exact (IsUltrametricDist.norm_add_le_max ..).trans
        (max_le (aux (h.small ..) (h.small ..)) (aux (h.small ..) (h.small ..)))
    · rw [norm_neg]
      exact aux (h.delta K hc x) (h.delta K hc y)

open Filter Topology

/-- Correcting approximate representations. -/
public theorem correction [CompleteSpace A] (f : G → A)
    (h1 : f 1 = 1) (hb : ∀ x, ‖f x‖ ≤ 1)
    (h : ∀ x y, ‖f (x * y) - f x * f y‖ < 1) :
    ∃ ρ : G →* A, ∀ x, ‖ρ x - f x‖ < 1 := by
  obtain ⟨z, hz⟩ := Finite.exists_max (fun z : G × G => ‖err f z.1 z.2‖)
  let ε := ‖err f z.1 z.2‖
  have h0 : 0 ≤ ε := norm_nonneg _
  have hlt : ε < 1 := h ..
  let u (n : ℕ) := (fun g => g + Δ K g)^[n] f
  have usucc (n) : u (n + 1) = u n + Δ K (u n) := Function.iterate_succ_apply' ..
  have hu (n : ℕ) : Approx (u n) (ε ^ 2 ^ n) := by
    induction n with
    | zero =>
      rw [pow_zero, pow_one]
      exact ⟨h1, hb, fun x y => hz (x, y)⟩
    | succ n ih =>
      rw [usucc, pow_succ, pow_mul]
      exact ih.step K hc (pow_le_one₀ h0 hlt.le)
  have he : Tendsto (fun n : ℕ => ε ^ 2 ^ n) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one h0 hlt).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide))

  have bound (x) (n m) (nm : n ≤ m) : ‖u m x - u n x‖ ≤ ε ^ 2 ^ n := by
    induction m, nm using Nat.le_induction with
    | base => rw [sub_self, norm_zero]; positivity
    | succ m nm ih =>
      rw [usucc, Pi.add_apply, add_comm, add_sub_assoc]
      refine (IsUltrametricDist.norm_add_le_max ..).trans
        (max_le (((hu m).delta K hc x).trans ?_) ih)
      exact pow_le_pow_of_le_one h0 hlt.le (Nat.pow_le_pow_right (by decide) nm)
  have conv (x) : ∃ a, Tendsto (fun n => u n x) atTop (𝓝 a) := by
    apply cauchySeq_tendsto_of_complete
    refine Metric.cauchySeq_iff'.mpr fun d hd => ?_
    obtain ⟨N, hN⟩ := (he.eventually (gt_mem_nhds hd)).exists
    exact ⟨N, fun n hn => (dist_eq_norm_sub ..).trans_lt ((bound x N n hn).trans_lt hN)⟩
  choose r hr using conv
  have hone : r 1 = 1 := tendsto_nhds_unique (hr _) (by simp [fun n => (hu n).one])
  have hmul (x y) : r (x * y) = r x * r y :=
    sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_tendsto_of_tendsto'
      ((hr (x * y)).sub ((hr x).mul (hr y))).norm he
      (fun n => (hu n).small x y)))
  refine ⟨⟨⟨r, hone⟩, hmul⟩, fun x => lt_of_le_of_lt ?_ hlt⟩
  exact le_of_tendsto' ((hr x).sub_const (f x)).norm
    (fun n => by simpa only [pow_zero, pow_one] using! bound x 0 n (Nat.zero_le n))

end
end
end OAI.NumberTheory.Transcendence.MumfordTate.J.Jordan
