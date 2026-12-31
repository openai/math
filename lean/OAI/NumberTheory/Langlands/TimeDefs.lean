module

import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Analysis.Complex.Exponential

/-!
# Time

Time on a topological group: a continuous additive homomorphism to ℝ,
proper and nonzero. Includes arithmetic and archimedean Weil groups
(time = log of Weil absolute value).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

/-- Time on a topological group. -/
class HasTime (G : Type*) [Group G] [TopologicalSpace G] where
  /-- Time. -/
  time : G → ℝ
  time_mul : ∀ a b, time (a * b) = time a + time b
  continuous_time : Continuous time
  compact_time : ∀ a b, IsCompact (time ⁻¹' Set.Icc a b)
  exists_pos : ∃ g, 0 < time g

attribute [continuity, fun_prop] HasTime.continuous_time
attribute [simp] HasTime.time_mul

open HasTime

variable {G : Type*} [Group G] [TopologicalSpace G] [HasTime G]

@[simp] theorem HasTime.time_one : time (1 : G) = 0 := by
  simpa using time_mul (1 : G) 1

@[simp] theorem HasTime.time_inv (g : G) : time g⁻¹ = -time g := by
  rw [eq_neg_iff_add_eq_zero, ← time_mul, inv_mul_cancel, time_one]


instance : HasTime (Multiplicative ℝ) where
  time := Multiplicative.toAdd
  time_mul _ _ := rfl
  continuous_time := continuous_id
  compact_time a b := (isCompact_Icc : IsCompact (Set.Icc a b))
  exists_pos := ⟨Multiplicative.ofAdd 1, zero_lt_one⟩

instance {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K] :
    HasTime (G × K) where
  time x := time x.1
  time_mul _ _ := time_mul ..
  continuous_time := continuous_time.comp continuous_fst
  compact_time a b := by
    convert (compact_time (G := G) a b).prod (isCompact_univ (X := K)) using 1
    ext
    simp
  exists_pos := by
    obtain ⟨g, h⟩ := exists_pos (G := G)
    exact ⟨(g, 1), h⟩

variable (G) in
/-- Norm-power character: exponent times time, exponentiated. -/
def HasTime.expChar (s : ℂ) : G →ₜ* ℂ where
  toFun g := Complex.exp (s * time g)
  map_one' := by simp
  map_mul' := by simp [mul_add, Complex.exp_add]
  continuous_toFun := by fun_prop

end OAI.NumberTheory.Langlands
