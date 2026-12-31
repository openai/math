module

public import OAI.NumberTheory.Langlands.Profile.Roll
import OAI.MeasureTheory.Langlands.FiniteHaarProbability
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integration on a roll

Mass and moment integrals in terms of the finite table of contributions.
-/

public section
set_option autoImplicit false

noncomputable section
open Set Function Multiplicative MeasureTheory

namespace OAI.NumberTheory.Langlands.Profile

open MeasureTheory.Langlands
open Digit TimeGroup

theorem _root_.OAI.NumberTheory.Langlands.Digit.unwind (p : ℕ) [Fact p.Prime] {f : ℝ → ℝ} (hf : Integrable f) :
    (∫ x, f x) = ∑' k : ℤ, ∫ u in slit p, f (u + k * logP p) := by
  have h := isAddFundamentalDomain_Ioc (logP_pos p) (-logP p)
  rw [neg_add_cancel] at h
  let e : ℤ ≃ AddSubgroup.zmultiples (logP p) :=
    Equiv.ofInjective _ (zsmul_left_strictMono (logP_pos p)).injective
  rw [h.integral_eq_tsum'' f hf, ← e.tsum_eq]
  refine tsum_congr fun k => setIntegral_congr_fun measurableSet_Ioc ?_
  intro u hu
  change f (k • logP p + u) = _
  rw [zsmul_eq_mul, add_comm]

variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (X : Profile G)

theorem mass_by_times [Fintype G] :
    Integrable (fun u => ∑ g, X (ofAdd u,g)) ∧
    (∫ u, ∑ g, X (ofAdd u,g)) = Nat.card G * X.mass := by
  let μ (u : ℝ) := ∫ g, X (ofAdd u,g) ∂haarProb G
  have hm : X.mass = ∫ u, μ u := integral_prod X X.integrable
  have hi : Integrable μ := X.integrable.integral_prod_left
  have he : (fun u => ∑ g, X (ofAdd u,g)) = fun u => Nat.card G * μ u := by
    funext u
    dsimp only [μ]
    rw [integral_fintype Integrable.of_finite]
    simp [haarProb_real_singleton, Finset.mul_sum]
  rw [he, integral_const_mul, hm]
  exact ⟨hi.const_mul _, rfl⟩

variable [Finite G] (p : ℕ) [Fact p.Prime]

theorem roll_mass :
    (∫ u in slit p, (X.roll p u).sum fun _ x => x) = Nat.card G * X.mass := by
  let := Fintype.ofFinite G
  obtain ⟨s,h⟩ := X.roll_support_bound p (-logP p) 0
  let f (u : ℝ) := ∑ g, X (ofAdd u,g)
  have h' (k : ℤ) (hk : k ∉ s) : (∫ u in slit p, f (u + k * logP p)) = 0 := by
    rw [← integral_zero ℝ ℝ (μ := volume.restrict (slit p))]
    exact setIntegral_congr_fun measurableSet_Ioc fun u hu =>
      Finset.sum_eq_zero fun g _ => h u (Ioc_subset_Icc_self hu) k hk g
  rw [← X.mass_by_times.2, unwind p X.mass_by_times.1, tsum_eq_sum h', ← integral_finsetSum]
  · refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    have hs : (X.roll p u).support ⊆ s ×ˢ Finset.univ := by
      rintro ⟨k,g⟩ hk
      rw [Finset.mem_product]
      exact ⟨by_contra fun h' => Finsupp.mem_support_iff.mp hk (h u (Ioc_subset_Icc_self hu) k h' g),
        Finset.mem_univ _⟩
    rw [Finsupp.sum_of_support_subset _ hs _ (fun _ _ => rfl), Finset.sum_product]
    rfl
  · exact fun _ _ => (X.mass_by_times.1.comp_add_right _).integrableOn

theorem roll_moment :
    (∫ u in slit p, Real.exp u * (X.roll p u).sum fun z x => (p : ℝ)^z.1 * x)
      = Nat.card G * X.moment := by
  rw [show X.moment = (X.weight 1).mass by simp [moment, mass], ← roll_mass (p := p)]
  refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
  have e (z : ℤ × G) :
      (X.weight 1).roll p u z = Real.exp u * ((p : ℝ)^z.1 * X.roll p u z) := by
    have he : Real.exp (z.1 * logP p) = (p : ℝ)^z.1 := by
      rw [logP, ← Real.log_zpow, Real.exp_log]
      exact zpow_pos (by exact_mod_cast (Fact.out : Nat.Prime p).pos) _
    simp only [roll_apply, weight_apply, toAdd_ofAdd, one_mul, Real.exp_add, he, mul_assoc]
  have hs : ((X.weight 1).roll p u).support ⊆ (X.roll p u).support := by
    intro z
    simp [e]
  rw [Finsupp.sum_of_support_subset _ hs _ (fun _ _ => rfl)]
  simp [Finsupp.sum, Finset.mul_sum, e]

end OAI.NumberTheory.Langlands.Profile
