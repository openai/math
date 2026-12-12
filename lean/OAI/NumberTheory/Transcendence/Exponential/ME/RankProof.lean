module

public import OAI.NumberTheory.Transcendence.Exponential.ME.Rank
public import OAI.NumberTheory.Transcendence.Exponential.ME.Test
import OAI.NumberTheory.Transcendence.Exponential.ME.Dimension
import OAI.NumberTheory.Transcendence.Exponential.ME.Wronskian

/-! # Rank-sensitive zero estimate

Combine the test space dimension bound with the automorphic Wronskian.
For all large parameters a nonzero certificate would give a nonzero
modular form whose orders capture, up to a rank factor, high simultaneous
test vanishings (at any place and frame). Its weight is controlled with
the same rank factor thanks to the block argument.

The application at the cusp gives the Rank node for Tate separation.
The same weight and order bounds will be key in CM separation.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology

open Module

variable {p : Param}

private lemma system (P : p.ArrayCoeff) (v : Frame) (hv : v ≠ 0)
    (z : Option ℍ) (N : ℕ)
    (ht : ∀ r : ℕ, r < p.tests → Vanish z N (testFn P r v)) :
    ∃ x : Fin (testRank P) → testHull P, LinearIndependent ℂ x ∧
      ∀ i, Vanish z N (x i) := by
  let g : testSpace P →ₗ[ℂ] testHull P := (columns v).restrict (fun _ => columns_mem P v)
  have hg : Function.Injective g := fun _ _ he =>
    Subtype.ext (columns_injective hv (congrArg Subtype.val he))
  have hw (a) (ha : a ∈ testSpace P) : Vanish z N (columns v a) := by
    induction ha using Submodule.span_induction with
    | mem _ h => obtain ⟨r, rfl⟩ := h; exact ht r r.isLt
    | zero => rw [map_zero]; exact .zero
    | add _ _ _ _ hx hy => rw [map_add]; exact hx.add hy
    | smul _ _ _ hx => rw [map_smul]; exact hx.smul _
  let b := finBasis ℂ (testSpace P)
  exact ⟨g ∘ b, b.linearIndependent.map' g (LinearMap.ker_eq_bot.mpr hg),
    fun i => hw _ (b i).property⟩

lemma large_depth : ∀ᶠ p : Param in large, 0 < p.depth := by
  rw [eventually_curry_iff]
  filter_upwards [eventually_gt_atTop 0] with n hn using
    Eventually.of_forall fun _ => pow_pos hn _

private lemma large_weight :
    ∀ᶠ p : Param in large,
      0 < p.k ∧
      2 * (blocks p * (total p.d + 1) * p.tests) * p.depth ^ 2 ≤ p.k ∧
      13 * (blocks p * (total p.d + 1)) < p.depth ^ 2 := by
  rw [eventually_curry_iff]
  filter_upwards [eventually_gt_atTop 117] with n hn
  have hn0 : 0 < n := by omega
  filter_upwards [eventually_gt_atTop (2 * (n ^ 13 * (8 * n ^ 53 + 1)) * (n ^ 40)^3)] with m hm
  dsimp [blocks, Param.k, Param.tests, total, Param.d, Param.depth, Param.L]
  have hm0 : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hm
  refine ⟨by positivity, ?_, ?_⟩
  · apply le_trans _ (Nat.mul_le_mul_right _ hm.le)
    exact le_of_eq (by ring)
  · have h : 8 * n ^ 53 + 1 ≤ 9 * n ^ 53 := by
      have := pow_pos hn0 53
      omega
    calc
      _ ≤ 13 * (n ^ 13 * (9 * n ^ 53)) := by gcongr
      _ = 117 * n ^ 66 := by ring
      _ < n * n ^ 66 := by gcongr

      _ ≤ _ := by rw [← pow_mul, ← pow_succ']; exact Nat.pow_le_pow_right hn0 (by decide)

/-- Rank-sensitive order certificate. `R` is the rank of the tests; it
appears on both sides (weight upper bound and vanishing lower bound). -/
theorem order_certificate :
    ∀ᶠ p : Param in large, ∀ P : p.ArrayCoeff, P ≠ 0 →
      ∃ (R w : ℕ) (F : ModularForm 𝒮ℒ (12 * w)),
        w < R * (p.depth ^ 2 * p.k) ∧ F ≠ 0 ∧
        ∀ (v : Frame), v ≠ 0 → ∀ (z : Option ℍ) (N : ℕ), p.k ≤ N * p.depth ^ 2 →
          (∀ r : ℕ, r < p.tests → Vanish z N (testFn P r v)) → Vanish z (R * N) F := by
  filter_upwards [large_depth, large_weight] with p hy hp
  obtain ⟨hk, hsmall, hbound⟩ := hp
  intro P hP
  let n := finrank ℂ (testHull P)
  let R := testRank P
  have hR : 0 < R := testRank_pos P hP
  have hns : 2 * n * p.depth ^ 2 ≤ p.k := by
    apply le_trans _ hsmall
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      ((finrank_testHull P).trans (Nat.mul_le_mul_left _ (testRank_le P))))
  have hnk : n ≤ p.k := by
    exact le_trans (by
      simpa using Nat.mul_le_mul (show n ≤ 2 * n by omega)
        (show 1 ≤ p.depth ^ 2 from pow_pos hy _)) hns
  let w := (12 * p.k + n - 1) * n
  have he : wrWeight (12 * p.k) (finrank ℂ (testHull P)) = w := by
    unfold w
    rw [wrWeight_eq, Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast
    rfl

  have hj := exists_automorphic_wronskian (12 * p.k) (testHull P) (log_testHull P)
    (slash_testHull P)
  rw [he] at hj
  obtain ⟨F, hF, ho⟩ := hj
  refine ⟨R, w, F, ?_, hF, ?_⟩
  · calc
      w ≤ (13 * p.k) * (blocks p * (total p.d + 1) * R) :=
        Nat.mul_le_mul (by omega) (finrank_testHull P)
      _ = R * ((13 * (blocks p * (total p.d + 1))) * p.k) := by ring
      _ < _ := by gcongr
  · intro v hv z N hN ht
    obtain ⟨x, hx, hxv⟩ := system P v hv z N ht
    apply (ho z N R x hx hxv).of_le
    rw [mul_left_comm 12]
    apply Nat.mul_le_mul_left
    have : 2 * n ≤ N := Nat.le_of_mul_le_mul_right (hns.trans hN) (pow_pos hy _)
    change N ≤ 12 * (N - n)
    omega

end OAI.NumberTheory.Transcendence.Exponential.ME.Modular

namespace OAI.NumberTheory.Transcendence.Exponential.ME

open _root_.OAI.NumberTheory.Transcendence.Exponential.ME.Modular

theorem Rank.assemblyStep : Rank where
  vanishing := by
    filter_upwards [order_certificate, large_depth] with p hp hy
    intro P ht
    by_contra hP
    obtain ⟨R, w, F, hw, hF, ho⟩ := hp P hP
    have hv : ((1, 0) : Frame) ≠ 0 := fun he => one_ne_zero (congrArg Prod.fst he)
    have hN : p.k ≤ p.depth ^ 2 * p.k * p.depth ^ 2 := by
      have hs : 1 ≤ p.depth ^ 2 := pow_pos hy _
      simpa using Nat.mul_le_mul (Nat.mul_le_mul_right p.k hs) hs
    have h := ho _ hv none _ hN fun r hr => LogQ.base (inQ_testFn P r) (ht r hr)
    have hle := order_le F hF h
    omega
  inversion P r z hz := by
    simpa only [qmap_apply] using! inversion_test P r ⟨z, hz⟩

end OAI.NumberTheory.Transcendence.Exponential.ME
