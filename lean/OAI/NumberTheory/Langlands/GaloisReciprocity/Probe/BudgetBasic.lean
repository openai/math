module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Budget
import OAI.NumberTheory.Langlands.AbsIndexIntegral

/-!
# Elementary budget identities
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

open _root_.MeasureTheory

variable {S : OpenSubgroup (AbsGal ℚ)}

namespace Mark
variable (M : Mark S) (q : Nat.Primes)

lemma fraction_pos : 0 < M.fraction q :=
  inv_pos.mpr (Nat.cast_pos.mpr (AbsGal.inertia_relIndex_pos _ (M.J_open q)))

lemma upperFraction_of_nonpos {r} (hr : r ≤ 0) : M.upperFraction q r = M.fraction q := by
  rw [upperFraction, AbsGal.upper_of_nonpos _ hr]
  rfl

lemma upperFraction_pos (r) : 0 < M.upperFraction q r :=
  inv_pos.mpr (Nat.cast_pos.mpr (AbsGal.upper_relIndex_pos _ (M.J_open q) r))

lemma upperFraction_le (r) : M.upperFraction q r ≤ 1 :=
  inv_le_one_of_one_le₀ (by exact_mod_cast (AbsGal.upper_relIndex_pos _ (M.J_open q) r))

lemma exterior_nonneg : 0 ≤ M.exterior q :=
  integral_nonneg (fun r => sub_nonneg.mpr (M.upperFraction_le q r))

lemma rent_nonneg : 0 ≤ M.rent q := by
  have h : (1 : ℝ) / M.l ≤ 1 := by
    by_cases h : M.l = 0
    · simp [h]
    · rw [one_div]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)
  exact add_nonneg (M.exterior_nonneg q) (mul_nonneg (M.fraction_pos q).le (sub_nonneg.mpr h))

lemma integrable_exterior (a : ℝ) :
    IntegrableOn (fun r => 1 - M.upperFraction q r) (Set.Ioi a) :=
  AbsGal.integrableOn_upper_exterior _ (M.J_open q) a

lemma exterior_eq :
    M.exterior q = 1 - M.fraction q + ∫ r in Set.Ioi (0 : ℝ), 1 - M.upperFraction q r := by
  have ha : (-1 : ℝ) ≤ 0 := by simp
  rw [exterior, ← Set.Ioc_union_Ioi_eq_Ioi ha,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      ((M.integrable_exterior q _).mono_set Set.Ioc_subset_Ioi_self) (M.integrable_exterior q _)]
  congr 1
  calc
    _ = ∫ _r in Set.Ioc (-1 : ℝ) 0, 1 - M.fraction q :=
      setIntegral_congr_fun measurableSet_Ioc (fun r hr => by rw [M.upperFraction_of_nonpos q hr.2])
    _ = _ := by simp [Measure.real]

lemma rent_eq :
    M.rent q = 1 - M.fraction q / M.l +
      ∫ r in Set.Ioi (0 : ℝ), 1 - M.upperFraction q r := by
  rw [rent, exterior_eq, mul_sub, ← mul_div_assoc, mul_one]
  abel

end Mark

namespace Modulation

lemma mass_nonneg (m : Modulation S) : 0 ≤ m.mass :=
  integral_nonneg (fun _ => sq_nonneg _)

lemma taxMass_nonneg (m : Modulation S) {M : Mark S} (h : M.Basic) :
    0 ≤ m.taxMass M :=
  integral_nonneg (fun g => mul_nonneg (sq_nonneg _) (h.tax_nonneg g))

variable {m : Modulation S} {ℓ : ℕ}

lemma Basic.mass_pos (h : m.Basic) {g} (hg : m.b g ≠ 0) : 0 < m.mass :=
  (h.lc.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) (fun _ => sq_nonneg _) (pow_ne_zero _ hg)

lemma Good.bill_nonneg (h : m.Good ℓ) (q : Nat.Primes) : 0 ≤ m.bill q := by
  cases he : m.toll q with
  | ordinary c =>
    rw [m.bill_ordinary he]
    exact mul_nonneg m.mass_nonneg (Nat.cast_nonneg _)
  | marked M =>
    rw [m.bill_marked he]
    exact add_nonneg (mul_nonneg m.mass_nonneg (M.rent_nonneg q))
      (m.taxMass_nonneg (h.marked _ _ he).toBasic)

lemma Good.total_nonneg (h : m.Good ℓ) : 0 ≤ m.total :=
  finsum_nonneg fun q => mul_nonneg
    (Real.log_nonneg (by exact_mod_cast q.prop.one_lt.le)) (h.bill_nonneg q)

lemma total_eq {s : Finset Nat.Primes} (hs : ∀ q, q ∉ s → m.toll q = .ordinary 0) :
    m.total = ∑ q ∈ s, Real.log q.val * m.bill q :=
  finsum_eq_sum_of_support_subset _ (fun q hq => by
    by_contra hn
    exact hq (mul_eq_zero_of_right _ (m.bill_zero (hs q hn))))

end Modulation
end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
