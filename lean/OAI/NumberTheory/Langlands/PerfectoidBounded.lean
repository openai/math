module

public import OAI.NumberTheory.Langlands.Ainf.Kernel
public import OAI.NumberTheory.Langlands.Witt.Bounded.Gauss

import OAI.NumberTheory.Langlands.Witt.Bounded.SupNorm
import OAI.ArithmeticGeometry.Langlands.PadicAlg

/-!
# Extending theta to bounded Witt vectors
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Witt.Bounded
open scoped SupNorm
open Filter Topology

variable {p : ℕ} [Fact p.Prime]
variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R] [NormOneClass R]
  [NormPowClass R] [CharP R p] [PerfectRing R p]

public lemma exists_mul_teich (t : R) (ht : ‖t‖ < 1) (x : Bounded p R) :
    ∃ n : ℕ, ∃ y, teich p t ^ n * x = of y := by
  have h : Tendsto (fun n : ℕ => ‖t‖^n * ‖x‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) ht).mul_const ‖x‖
  obtain ⟨n,hn⟩ := (h.eventually (gt_mem_nhds zero_lt_one)).exists
  have : ‖teich p t ^ n * x‖ ≤ 1 := by
    apply (norm_mul_le ..).trans
    rw [norm_pow_eq, norm_teich]
    exact hn.le
  obtain ⟨y,hy⟩ := (norm_le_one_iff _).mp this
  exact ⟨n,y,hy.symm⟩

public lemma isLocalization_teich (t : unitBall R) (ht : ‖t‖ < 1) (hu : IsUnit t.val) :
    IsLocalization.Away (Laurent.teich p t) (Bounded p R) := by
  apply IsLocalization.Away.mk
  · rw [of_teich]
    exact hu.map _
  · intro x
    obtain ⟨n,y,hy⟩ := exists_mul_teich t.val ht x
    exact ⟨n,y, by rw [of_teich, mul_comm]; exact hy⟩
  · exact fun a b h => ⟨0, by rw [of_injective h]⟩

end OAI.NumberTheory.Langlands.Witt.Bounded

namespace OAI.NumberTheory.Langlands.Ainf

open ArithmeticGeometry.Langlands Langlands
open Langlands.Witt

variable {p : ℕ} [Fact p.Prime]
variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℚ_[p] A]
  [IsUltrametricDist A] [NormOneClass A] [NormPowClass A] [CompleteSpace A] [Perfectoid p A]

private lemma pinv (p : ℕ) [Fact p.Prime] : (p : ℝ)⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt)

private theorem exists_thetaBounded :
    ∃ f : Bounded p (Tilt p A) →ₐ[ℚ_[p]] A, ∀ x, f (Bounded.of x) = thetaQ p A x := by
  obtain ⟨t,ht,-⟩ := Perfectoid.deep (p := p) (A := A)
  have ht' : ‖(t : Tilt p A)‖ < 1 := ht.trans_lt (pinv p)
  let s := Laurent.teich p (⟨t, ht'.le⟩ : unitBall (Tilt p A))
  have : IsLocalization.Away s (Bounded p (Tilt p A)) :=
    Bounded.isLocalization_teich _ ht' t.isUnit
  have hu : IsUnit (thetaQ p A s) := by
    unfold s
    rw [thetaQ_teich]
    exact t.isUnit.map Tilt.sharp
  let f : Bounded p (Tilt p A) →+* A := IsLocalization.Away.lift s hu
  have hf (x) : f (Bounded.of x) = thetaQ p A x :=
    IsLocalization.Away.lift_eq ..
  refine ⟨⟨f, fun x => ?_⟩, hf⟩
  exact (hf (algebraMap ℚ_[p] (AinfQ p A) x)).trans (thetaQ_algebraMap x)

variable (p A) in
/-- Extension of theta to bounded rational Witt vectors. -/
public def thetaBounded : Bounded p (Tilt p A) →ₐ[ℚ_[p]] A :=
  exists_thetaBounded.choose

public section

@[simp] lemma thetaBounded_of (x : AinfQ p A) :
    thetaBounded p A (Bounded.of x) = thetaQ p A x :=
  exists_thetaBounded.choose_spec x


@[simp] lemma thetaBounded_teich (x : Tilt p A) :
    thetaBounded p A (Bounded.teich p x) = x.sharp := by
  obtain ⟨t,ht,-⟩ := Perfectoid.deep (p := p) (A := A)
  let z : Tilt p A := t
  have he (y : Tilt p A) (hy : ‖y‖ ≤ 1) :
      thetaBounded p A (Bounded.teich p y) = y.sharp := by
    simpa using thetaBounded_of (Laurent.teich p (⟨y,hy⟩ : unitBall (Tilt p A)))
  obtain ⟨n,u,hu⟩ := Bounded.exists_mul_teich z (ht.trans_lt (pinv p)) (Bounded.teich p x)
  have h : ‖z ^ n * x‖ ≤ 1 := by
    open scoped Bounded.SupNorm in
      rw [← Bounded.norm_teich (p := p), map_mul, map_pow, hu]
    exact Bounded.norm_of_le_one _
  have := he _ h
  rw [map_mul, map_pow, map_mul, map_pow, he z (ht.le.trans (pinv p).le), map_mul, map_pow] at this
  exact ((t.isUnit.map Tilt.sharp).pow n).mul_right_inj.mp this

omit [Perfectoid p A] in
lemma norm_theta_le_gauss (x : Ainf p A) :
    ‖theta p A x‖ ≤ (Bounded.of (Laurent.of x)).gauss 1 := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro c hc
  have hc' := (Bounded.gauss_nonneg zero_lt_one _).trans_lt hc
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hc' (pinv p)
  have hd := map_dvd (theta p A) (WittVector.dvd_sub_sum x n)
  rw [map_pow, map_natCast, map_sub, PadicAlg.pow_dvd] at hd
  refine (show ∀ a b : unitBall A, ‖a-b‖ ≤ c → ‖b‖ ≤ c → ‖a‖ ≤ c from
    fun a b h h' => by rw [← sub_add_cancel a b]
                       exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le h h')) _ _
      (hd.trans hn.le) ?_
  rw [map_sum]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hc'.le
  intro i _
  rw [map_mul, theta_teichmuller, map_pow, map_natCast, mul_comm]
  change ‖(p : A)^i * (x.digit i).val.sharp‖ ≤ _
  rw [PadicAlg.norm_pow_mul, Tilt.norm_sharp]
  apply le_trans _ hc.le
  simpa [Bounded.weight] using
    Bounded.weight_le_gauss zero_lt_one (Bounded.of (Laurent.of x)) i

omit [Perfectoid p A] in
lemma norm_thetaQ_le_gauss (x : AinfQ p A) :
    ‖thetaQ p A x‖ ≤ (Bounded.of x).gauss 1 := by
  obtain ⟨n,_,y,hy⟩ := Laurent.exists_clear x 0
  have h : ‖thetaQ p A (Laurent.of y)‖ ≤ (Bounded.of (Laurent.of y)).gauss 1 := by
    rw [thetaQ_of]; exact norm_theta_le_gauss y
  rw [← hy, mul_comm, map_mul, map_pow, map_natCast, PadicAlg.norm_pow_mul,
    map_mul, map_pow, map_natCast, ← map_natCast (algebraMap ℚ_[p] (Bounded p (Tilt p A))), ← map_pow,
    ← Algebra.smul_def, Bounded.gauss_smul zero_lt_one, norm_pow, Padic.norm_p] at h
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  exact le_of_mul_le_mul_left h (by positivity)

lemma norm_thetaBounded_le (x : Bounded p (Tilt p A)) :
    ‖thetaBounded p A x‖ ≤ x.gauss 1 := by
  obtain ⟨t,ht,ht'⟩ := Perfectoid.deep (p := p) (A := A)
  let z : Tilt p A := t
  let u : Tilt p A := (↑t⁻¹)
  obtain ⟨n,y,hy⟩ := Bounded.exists_mul_teich z (ht.trans_lt (pinv p)) x
  have hd : ‖thetaBounded p A (Bounded.of y)‖ ≤ (Bounded.of y).gauss 1 := by
    rw [thetaBounded_of]; exact norm_thetaQ_le_gauss y
  rw [← hy, ← map_pow, map_mul, thetaBounded_teich] at hd
  have e : (u^n).sharp * (z^n).sharp = 1 := by
    rw [← map_mul, ← mul_pow, show u*z = 1 from t.inv_mul, one_pow, map_one]
  rw [← one_mul (thetaBounded p A x), ← e, mul_assoc]
  apply (norm_mul_le ..).trans
  apply (mul_le_mul_of_nonneg_left
    (hd.trans (Bounded.gauss_mul_le zero_lt_one ..)) (norm_nonneg _)).trans
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  rw [← mul_assoc, Bounded.gauss_teich zero_lt_one, Real.rpow_one, Tilt.norm_sharp,
    norm_pow_eq, norm_pow_eq, ht, ht', ← mul_pow, mul_inv_cancel₀ hp.ne', one_pow, one_mul]

lemma Generator.thetaBounded_eq_zero {ξ : Ainf p A} (hξ : Generator ξ)
    (x : Bounded p (Tilt p A)) :
    thetaBounded p A x = 0 ↔ Bounded.of (Laurent.of ξ) ∣ x := by
  constructor
  · intro hx
    obtain ⟨t,ht,-⟩ := Perfectoid.deep (p := p) (A := A)
    obtain ⟨n,y,hy⟩ := Bounded.exists_mul_teich _ (ht.trans_lt (pinv p)) x
    have h : thetaQ p A y = 0 := by
      rw [← thetaBounded_of, ← hy, map_mul, hx, mul_zero]
    apply ((t.isUnit.map (Bounded.teich p)).pow n).dvd_mul_left.mp
    rw [hy]
    exact map_dvd _ ((hξ.thetaQ_eq_zero y).mp h)
  · rintro ⟨y,rfl⟩
    rw [map_mul, thetaBounded_of, thetaQ_of, hξ.1, Subring.coe_zero, zero_mul]

end
end OAI.NumberTheory.Langlands.Ainf
