module

public import OAI.NumberTheory.Transcendence.Shared.TateShift
public import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# The univariate Tate algebra at radius one is principal

Short proof using the distance to a principal ideal, and a
minimal largest index above a threshold.
-/

@[expose] public section

namespace PowerSeries.Tate

open Filter Topology

variable {K : Type*} [NormedField K] [IsUltrametricDist K]
  {f g : Tate K 1} {i j : ℕ}

def Highest (f : Tate K 1) (i : ℕ) : Prop :=
  ‖coeff i (forget f)‖ = ‖f‖ ∧
    ∀ j, i < j → ‖coeff j (forget f)‖ < ‖f‖

lemma coeff_norm_le (f : Tate K 1) (i : ℕ) : ‖coeff i (forget f)‖ ≤ ‖f‖ := by
  simpa using coeff_le f i

lemma finite_above (f : Tate K 1) {a : ℝ} (ha : 0 < a) :
    {i | a ≤ ‖coeff i (forget f)‖}.Finite := by
  have h : Tendsto (fun i => ‖coeff i (forget f)‖) cofinite (𝓝 0) := by
    simpa [Nat.cofinite_eq_atTop] using
      (PowerSeries.isRestricted_iff' 1 _).mp f.restricted
  simpa [mem_cofinite] using h.eventually (gt_mem_nhds ha)

lemma exists_eq_coeff_norm (f : Tate K 1) : ∃ i, ‖coeff i (forget f)‖ = ‖f‖ := by
  by_cases h : f = 0
  · exact ⟨0, by simp [h]⟩
  have : ∃ i, coeff i (forget f) ≠ 0 := by
    by_contra! hh
    exact h (by ext i; simp [hh])
  obtain ⟨i, hi⟩ := this
  obtain ⟨j, hj, le⟩ := Set.exists_max_image _ (fun j => ‖coeff j (forget f)‖)
    (finite_above f (norm_pos_iff.mpr hi)) ⟨i, by simp⟩
  exact ⟨j, (f.coeff_norm_le j).antisymm (norm_le_iff.mpr (by
    intro k
    rw [one_pow, mul_one]
    exact (le_or_gt _ _).elim (le k) fun p => p.le.trans hj))⟩

lemma exists_highest (hf : f ≠ 0) : ∃ i, Highest f i := by
  obtain ⟨i, hi⟩ := exists_eq_coeff_norm f
  obtain ⟨j, hj, le⟩ := Set.exists_max_image _ id
    (finite_above f (norm_pos_iff.mpr hf)) ⟨i, hi.ge⟩
  exact ⟨j, (f.coeff_norm_le j).antisymm hj, fun k hk => lt_of_not_ge (fun e => hk.not_ge (le k e))⟩

lemma Highest.pos (hi : Highest f i) : 0 < ‖f‖ :=
  (norm_nonneg _).trans_lt (hi.2 _ (Nat.lt_succ_self i))

lemma Highest.shift_lt (hi : Highest f i) : ‖shift (i+1) f‖ < ‖f‖ := by
  obtain ⟨k, hk⟩ := exists_eq_coeff_norm (shift (i+1) f)
  rw [← hk, coeff_shift]
  exact hi.2 _ (by omega)

lemma Highest.coeff_norm_mul (hi : Highest f i) (hj : Highest g j) :
    ‖coeff (i+j) (forget (f*g))‖ = ‖f‖ * ‖g‖ := by
  rw [map_mul, coeff_mul]
  rw [IsNonarchimedean.apply_sum_eq_of_lt
    (hna := IsUltrametricDist.isNonarchimedean_norm (R := K))
    (f_neg := fun a : K => norm_neg a)
    (hk := Finset.mem_antidiagonal.mpr (show (i,j).1 + (i,j).2 = i+j from rfl))]
  · rw [norm_mul, hi.1, hj.1]
  rintro ⟨a,b⟩ hab ne
  simp only [Finset.mem_antidiagonal] at hab
  rw [norm_mul, norm_mul, hi.1, hj.1]
  by_cases h : i < a
  · exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (hi.2 a h)
      (g.coeff_norm_le b) (norm_nonneg _) hj.pos
  have : j < b := by
    simp only [Ne, Prod.mk.injEq] at ne
    omega
  rw [mul_comm, mul_comm ‖f‖]
  exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (hj.2 b this)
    (f.coeff_norm_le a) (norm_nonneg _) hi.pos

instance : NormMulClass (Tate K 1) where
  norm_mul f g := by
    by_cases hf : f = 0
    · simp [hf]
    by_cases hg : g = 0
    · simp [hg]
    obtain ⟨i, hi⟩ := exists_highest hf
    obtain ⟨j, hj⟩ := exists_highest hg
    refine (norm_mul_le ..).antisymm ?_
    rw [← hi.coeff_norm_mul hj]
    exact coeff_norm_le ..

lemma highest_of_isUnit (hf : IsUnit f) : Highest f 0 := by
  obtain ⟨g, hg⟩ := isUnit_iff_exists_inv.mp hf
  obtain ⟨i, hi⟩ := exists_highest hf.ne_zero
  obtain ⟨j, hj⟩ := exists_highest (right_ne_zero_of_mul_eq_one hg)
  have : i = 0 := by
    by_contra ne
    have h := hi.coeff_norm_mul hj
    rw [← norm_mul, hg, map_one, coeff_one, ite_eq_right (by omega), norm_zero, norm_one] at h
    exact zero_ne_one h
  exact this ▸ hi

lemma unit_approx (hf : IsUnit f) :
    ∃ a : K, ‖f - algebraMap K _ a‖ < ‖a‖ := by
  have h := highest_of_isUnit hf
  refine ⟨constantCoeff (forget f), ?_⟩
  rw [← coeff_zero_eq_constantCoeff_apply, h.1, coeff_zero_eq_constantCoeff_apply,
    sub_eq_of_eq_add' (constant_add_shift_mul_var f).symm, norm_mul, norm_var, mul_one]
  exact h.shift_lt

lemma var_dvd : var ∣ f ↔ constantCoeff (forget f) = 0 := by
  constructor
  · rintro ⟨g, rfl⟩
    simp
  intro h
  have e := (constant_add_shift_mul_var f).symm
  rw [h, map_zero, zero_add] at e
  exact dvd_of_mul_left_eq _ e.symm

lemma prime_var : Prime (var : Tate K 1) := by
  refine ⟨var_ne_zero, fun h => ?_, fun a b => ?_⟩
  · simpa using (var_dvd.mp (h.dvd : var ∣ (1 : Tate K 1)))
  rw [var_dvd, var_dvd, var_dvd, map_mul, map_mul, mul_eq_zero]
  exact id

lemma Highest.lower_tail (hi : Highest f i) (b r : ℝ) (hr : 0 < r)
    (gap : ‖shift (i+1) f‖ < r * ‖f‖) (hb : 0 < b)
    (g : Tate K 1) (hg : ‖g‖ < b / r) :
    ∃ h, ∀ j ≥ i, ‖coeff j (forget (g - f*h))‖ < b := by
  obtain ⟨m, hm⟩ := (finite_above g hb).bddAbove
  suffices ∀ (n : ℕ) (g : Tate K 1), ‖g‖ < b / r →
      (∀ j ≥ i + n, ‖coeff j (forget g)‖ < b) →
      ∃ h, ∀ j ≥ i, ‖coeff j (forget (g - f*h))‖ < b from
    this (m+1) g hg fun j hj => lt_of_not_ge (fun e => by have := hm e; omega)
  intro n
  induction n with
  | zero =>
    intro g _ t
    exact ⟨0, by simpa⟩
  | succ n ih =>
    intro g hg t
    let a := coeff (i+n) (forget g) / coeff i (forget f)
    have nz : coeff i (forget f) ≠ 0 := norm_pos_iff.mp (hi.1.symm ▸ hi.pos)
    have bound : ‖a‖ * ‖f‖ < b / r := by
      unfold a
      rw [norm_div, hi.1, div_mul_cancel₀ _ hi.pos.ne']
      exact (g.coeff_norm_le _).trans_lt hg
    have small : ‖a‖ * ‖shift (i+1) f‖ < b := by
      refine (mul_le_mul_of_nonneg_left gap.le (norm_nonneg a)).trans_lt ?_
      rwa [mul_comm r, ← mul_assoc, ← lt_div_iff₀ hr]
    obtain ⟨h, hh⟩ := ih (g - f*(a • var^n)) (by
      rw [sub_eq_add_neg]
      refine (norm_add_le_max ..).trans_lt (max_lt hg ?_)
      simpa [norm_smul, norm_pow, norm_mul] using bound) (by
        rintro j hj
        rw [mul_smul_comm, map_sub, map_sub, map_smul, map_smul, map_mul, map_pow, forget_var,
          coeff_mul_X_pow', ite_eq_left (by omega), smul_eq_mul]
        rcases hj.eq_or_lt with rfl|hj
        · dsimp only [a]
          rw [Nat.add_sub_cancel, div_mul_cancel₀ _ nz, sub_self, norm_zero]
          exact hb
        rw [sub_eq_add_neg]
        refine (IsUltrametricDist.norm_add_le_max ..).trans_lt
          (max_lt (t j (by omega)) ?_)
        rw [norm_neg, norm_mul]
        refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) small
        have := (shift (i+1) f).coeff_norm_le (j-n-(i+1))
        rwa [coeff_shift, Nat.sub_add_cancel (by omega)] at this)
    exact ⟨a • var^n + h, by rwa [mul_add, ← sub_sub]⟩

variable [CompleteSpace K]

lemma Highest.closed (hi : Highest f i) : IsClosed (Set.range (f * ·)) := by
  refine (AntilipschitzWith.of_le_mul_dist (K := NNReal.mk ‖f‖⁻¹ (by positivity)) ?_).isClosed_range
    (LipschitzWith.of_dist_le_mul (K := NNReal.mk ‖f‖ (by positivity)) ?_).uniformContinuous
  · intro x y
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, NNReal.coe_mk, inv_mul_cancel_left₀ hi.pos.ne']
  · intro x y
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, NNReal.coe_mk]

lemma Highest.smaller (hi : Highest f i) (h : ¬ f ∣ g) :
    ∃ c j, Highest (g - f*c) j ∧ j < i := by
  let b := Metric.infDist g (Set.range (f * ·))
  have hb : 0 < b := (hi.closed.notMem_iff_infDist_pos (Set.range_nonempty _)).mp
    (fun ⟨_,e⟩ => h ⟨_,e.symm⟩)
  obtain ⟨r, gap, r1⟩ := exists_between ((div_lt_one hi.pos).mpr hi.shift_lt)
  have rp : 0 < r := lt_of_le_of_lt (by positivity) gap
  have lt : b < b / r := (lt_div_iff₀ rp).mpr (mul_lt_of_lt_one_right hb r1)
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ := (Metric.infDist_lt_iff (Set.range_nonempty _)).mp lt
  rw [dist_eq_norm] at hu
  obtain ⟨v, hv⟩ := hi.lower_tail b r rp ((div_lt_iff₀ hi.pos).mp gap) hb _ hu
  rw [sub_sub, ← mul_add] at hv
  have low : b ≤ ‖g - f*(u+v)‖ := by
    rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem ⟨_,rfl⟩
  obtain ⟨j, hj⟩ := exists_highest (norm_pos_iff.mp (hb.trans_le low))
  exact ⟨u+v, j, hj, lt_of_not_ge (fun e => (hv j e).not_ge (hj.1.symm ▸ low))⟩

instance : IsPrincipalIdealRing (Tate K 1) := by
  classical
  refine ⟨fun I => ?_⟩
  by_cases h : I = ⊥
  · rw [h]
    infer_instance
  have ex : ∃ i, ∃ f ∈ I, Highest f i := by
    obtain ⟨f, hf, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    obtain ⟨i, hi⟩ := exists_highest ne
    exact ⟨i, f, hf, hi⟩
  obtain ⟨f, hf, hi⟩ := Nat.find_spec ex
  refine ⟨f, le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr hf)⟩
  intro g hg
  apply Ideal.mem_span_singleton.mpr
  by_contra nd
  obtain ⟨c, j, hj, lt⟩ := hi.smaller nd
  exact Nat.find_min ex lt ⟨_, I.sub_mem hg (I.mul_mem_right _ hf), hj⟩

end PowerSeries.Tate
