module

public import OAI.NumberTheory.Langlands.LocalFieldBasic
public import Mathlib.NumberTheory.Padics.PadicNumbers

import Mathlib.Topology.Algebra.UniformRing

/-!
# Embedding the minimal local field

Here we construct `ℝ → K` and `ℚ_[p] → K` assuming the norm has the
corresponding normalization and the target is complete.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands

open Topology

/-- Extend an isometric ring homomorphism from a dense subring. -/
theorem exists_extend_isometry {R L K : Type*} [Ring R] [NormedField L]
    [NormedField K] [CompleteSpace K]
    (i : R →+* L) (f : R →+* K) (hi : DenseRange i)
    (hf : ∀ x, ‖f x‖ = ‖i x‖) :
    ∃ F : L →+* K, Isometry F ∧ ∀ x, F (i x) = f x := by
  let : PseudoMetricSpace R := .induced i inferInstance
  have hi' : Isometry i := fun _ _ => rfl
  have hf' : Isometry f := isometry_iff_dist_eq.mpr fun x y => by
    rw [dist_eq_norm_sub, ← map_sub, hf, map_sub, ← dist_eq_norm_sub]
    rfl
  have hu := hi'.isUniformInducing
  let F := IsDenseInducing.extendRingHom hu hi hf'.uniformContinuous
  have hF : Continuous F :=
    (uniformContinuous_uniformly_extend hu hi hf'.uniformContinuous).continuous
  have h : ∀ x, F (i x) = f x :=
    (hu.isDenseInducing hi).extend_eq hf'.continuous
  refine ⟨F, AddMonoidHomClass.isometry_of_norm F (fun x => ?_), h⟩
  exact hi.induction_on x (isClosed_eq hF.norm continuous_norm) (fun r => by rw [h, hf])

theorem exists_primeBase_hom {L K : Type*} [NormedField L] [CharZero L]
    [NormedField K] [CharZero K] [CompleteSpace K]
    (hd : DenseRange (Rat.cast : ℚ → L))
    (hn : ∀ n : ℕ, ‖(n : K)‖ = ‖(n : L)‖) :
    ∃ f : L →+* K, Isometry f := by
  have hi (i : ℤ) : ‖(i : K)‖ = ‖(i : L)‖ := by
    cases i with
    | ofNat n => simpa using hn n
    | negSucc n =>
      rw [Int.cast_negSucc, Int.cast_negSucc, norm_neg, norm_neg]
      simpa using hn (n + 1)
  have hq (q : ℚ) : ‖(q : K)‖ = ‖(q : L)‖ := by
    rw [Rat.cast_def, Rat.cast_def, norm_div, norm_div, hi, hn]
  obtain ⟨f, hf, -⟩ := exists_extend_isometry (Rat.castHom L) (Rat.castHom K) hd hq
  exact ⟨f, hf⟩

section Arch

variable (K : Type) [NormedField K] [CharZero K] [CompleteSpace K] [IsArch K]

private theorem exists_real_hom : ∃ f : ℝ →+* K, Isometry f :=
  exists_primeBase_hom Rat.denseRange_cast (fun n => by rw [IsArch.norm_nat]; simp)

/-- Canonical embedding of the reals in a complete archimedean field. -/
def realHom : ℝ →+* K :=
  (exists_real_hom K).choose

theorem isometry_realHom : Isometry (realHom K) :=
  (exists_real_hom K).choose_spec

end Arch

section NonArch

variable (K : Type*) [NormedField K] [IsUltrametricDist K] {p : ℕ}

theorem norm_natCast_one_of_coprime (h : ‖(p : K)‖ < 1) {n : ℕ}
    (hn : p.Coprime n) : ‖(n : K)‖ = 1 := by
  rcases hn.isCoprime with ⟨a, b, hab⟩
  apply (IsUltrametricDist.norm_natCast_le_one K n).eq_or_lt.resolve_right
  intro hlt
  have e : (a : K) * p + (b : K) * n = 1 := by
    simpa using congrArg (Int.cast : ℤ → K) hab
  have lt : ‖(a : K) * p + (b : K) * n‖ < 1 := by
    apply lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max ..)
    rw [norm_mul, norm_mul, max_lt_iff]
    constructor
    · exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
        (IsUltrametricDist.norm_intCast_le_one K a)) h
    · exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
        (IsUltrametricDist.norm_intCast_le_one K b)) hlt
  rwa [e, norm_one, lt_self_iff_false] at lt

variable [hp : Fact p.Prime] (h : ‖(p : K)‖ = (p : ℝ)⁻¹)
include h

theorem norm_natCast_eq_padic (n : ℕ) : ‖(n : K)‖ = ‖(n : ℚ_[p])‖ := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    by_cases hd : p ∣ n
    · obtain ⟨m, rfl⟩ := hd
      have hm : m ≠ 0 := right_ne_zero_of_mul hn
      have lt : m < p * m := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm) hp.out.one_lt
      rw [Nat.cast_mul, Nat.cast_mul, norm_mul, norm_mul, h, Padic.norm_p, ih m lt]
    · have hcop := hp.out.coprime_iff_not_dvd.mpr hd
      rw [Padic.norm_natCast_eq_one_iff.mpr hcop]
      exact norm_natCast_one_of_coprime K
        (h.trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt))) hcop

variable [CharZero K] [CompleteSpace K]

private theorem exists_padic_hom : ∃ f : ℚ_[p] →+* K, Isometry f :=
  exists_primeBase_hom (Padic.denseRange_ratCast p) (norm_natCast_eq_padic K h)

/-- Canonical embedding of the `p`-adics in a complete nonarchimedean field
with normalized `p`-adic norm. -/
def padicHom : ℚ_[p] →+* K := (exists_padic_hom K h).choose

theorem isometry_padicHom : Isometry (padicHom K h) :=
  (exists_padic_hom K h).choose_spec

end NonArch

end OAI.NumberTheory.Langlands
