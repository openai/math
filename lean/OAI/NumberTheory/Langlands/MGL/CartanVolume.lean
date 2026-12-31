module

public import OAI.NumberTheory.Langlands.MGL.Cartan
public import OAI.NumberTheory.Langlands.MGL.BorelDelta
public import OAI.NumberTheory.Langlands.MatrixGroupScale
public import OAI.NumberTheory.Langlands.Parabolic
import OAI.NumberTheory.Langlands.Blocks.Iwahori
import OAI.NumberTheory.Langlands.UnipScale
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Cartan double coset volumes

A finite covering argument gives the upper bound by inverse Borel modulus on the
dominant cone. In more detail, for `H` a principal congruence subgroup of positive
level, the Iwahori decomposition `H = U_H B^-_H` and contraction on lower Borel
give `H a K = U_H a K`. Moreover `U_H` itself is covered by δ(a)⁻¹ translates of
the subgroup `a U_H a⁻¹`. We also record the resulting small covering.
-/

public section

open MeasureTheory MeasureTheory.Measure Topology
open scoped Pointwise NNReal ENNReal

namespace OAI.NumberTheory.Langlands.MGL

section reps

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (U V : Subgroup G)

private lemma exists_reps (hu : IsCompact (U : Set G)) (hv : IsOpen (V : Set G)) :
    ∃ t : Finset G, (∀ x ∈ t, x ∈ U) ∧
      (∀ x ∈ U, ∃ y ∈ t, y⁻¹ * x ∈ V) ∧
      (∀ x ∈ t, ∀ y ∈ t, x⁻¹ * y ∈ V → x = y) := by
  classical
  let q := QuotientGroup.mk (s := V)
  let T := q '' (U : Set G)
  have := QuotientGroup.discreteTopology_iff.mpr hv
  have hT : T.Finite := (hu.image QuotientGroup.continuous_mk).finite_of_discrete
  let := hT.fintype
  choose y hy he using fun z : T ↦ z.prop
  refine ⟨Finset.univ.image y, ?_, ?_, ?_⟩
  · intro x hx; obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hx; exact hy z
  · intro x hx
    let z : T := ⟨q x, x, hx, rfl⟩
    exact ⟨y z, Finset.mem_image_of_mem _ (Finset.mem_univ z), QuotientGroup.eq.mp (he z)⟩
  · simp only [Finset.mem_image]
    rintro _ ⟨z, -, rfl⟩ _ ⟨w, -, rfl⟩ h
    exact congrArg y (Subtype.ext ((he z).symm.trans ((QuotientGroup.eq.mpr h).trans (he w))))

variable [MeasurableSpace G] [BorelSpace G]

private lemma measure_cosets (μ : Measure G) [IsHaarMeasure μ]
    (hv : IsOpen (V : Set G)) (h : V ≤ U) (t : Finset G) (ht : ∀ x ∈ t, x ∈ U)
    (hc : ∀ x ∈ U, ∃ y ∈ t, y⁻¹ * x ∈ V)
    (he : ∀ x ∈ t, ∀ y ∈ t, x⁻¹ * y ∈ V → x = y) :
    μ U = (t.card : ℝ≥0∞) * μ V := by
  let W (y : G) := (y⁻¹ * ·) ⁻¹' (V : Set G)
  have hu : (U : Set G) = ⋃ y ∈ t, W y := by
    refine Set.ext fun x ↦ ?_
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨hc x, ?_⟩
    rintro ⟨y, hy, hyx⟩
    change y⁻¹ * x ∈ V at hyx
    simpa using U.mul_mem (ht y hy) (h hyx)
  have hd : (t : Set G).PairwiseDisjoint W := by
    intro x hx y hy hn
    exact Set.disjoint_left.mpr fun z hz hz' ↦ hn (he x hx y hy
      (QuotientGroup.eq.mp ((QuotientGroup.eq.mpr hz).trans (QuotientGroup.eq.mpr hz').symm)))
  have hw (y) : μ (W y) = μ V := measure_preimage_mul μ _ _
  rw [hu, measure_biUnion_finset hd (fun _ _ ↦ hv.measurableSet.preimage (by fun_prop))]
  simp [hw]

end reps

variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K]
  [IsUltrametricDist K] {m : ℕ}
local notation "G" => MGL n K
local notation "N" => unip n K

variable [IsUnitVol K]

private lemma exists_upper_reps (a : Fin n → Kˣ)
    (ha : Monotone fun i ↦ ‖(a i : K)‖) (m : ℕ) :
    ∃ t : Finset N, (t.card : ℝ) = (borelDelta a)⁻¹ ∧
      (∀ x ∈ t, x.val ∈ congrK n K m) ∧
      ∀ u : N, u.val ∈ congrK n K m → ∃ x ∈ t,
        (diag a)⁻¹ * (x.val⁻¹ * u.val) * diag a ∈ congrK n K m := by
  borelize K
  let s := Blocks.ones n
  let g : borel n K := ⟨diag a⁻¹, diag_mem_borel _⟩
  let f : N →* N := .mk' (s.unipotentConj g) (s.unipotentConj_mul g)
  have ef (x) : (f x).val = (diag a)⁻¹ * x.val * diag a := by
    change diag a⁻¹ * x.val * _ = _
    simp [g]
  let U := (congrK n K m).subgroupOf N
  let V := U.comap f
  have hUo : IsOpen (U : Set N) := (isOpen_congrK ..).preimage continuous_subtype_val
  have hUc : IsCompact (U : Set N) :=
    isClosed_unip.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_congrK ..)
  have hVo : IsOpen (V : Set N) :=
    hUo.preimage (s.continuous_unipotentConj.comp (continuous_const.prodMk continuous_id))
  have h : V ≤ U := by
    intro x hx
    have hcon := s.contract_parabolic (s.unipotent_le_parabolic (f x).prop)
      (show (f x).val ∈ congrK n K m from hx) (a := a)
      (fun i j hij ↦ ha (by simpa [s] using hij))
    rw [ef, ← mul_assoc, mul_inv_cancel_left, mul_inv_cancel_right] at hcon
    exact hcon
  obtain ⟨t, ht, hc, he⟩ := exists_reps U V hUc hVo
  refine ⟨t, ?_, ht, fun u hu ↦ ?_⟩
  · let μ : Measure N := haar
    have hu : μ U ≠ 0 := (measure_pos_of_mem_nhds μ (hUo.mem_nhds U.one_mem)).ne'
    have hv : μ V = ENNReal.ofReal (borelDelta a) * μ U := by
      have e : HasJacobian μ μ f (borelDelta (a⁻¹)) := jacobian_unipConj_diag μ a⁻¹
      change μ (f ⁻¹' (U : Set N)) = _
      rw [e.preimage, map_inv, inv_inv]
    have e := measure_cosets U V μ hVo h t ht hc he
    rw [hv, ← mul_assoc] at e
    have e' := (ENNReal.mul_left_inj hu hUc.measure_lt_top.ne).mp (e.symm.trans (one_mul _).symm)
    apply eq_inv_of_mul_eq_one_left
    simpa [ENNReal.toReal_ofReal (borelDelta_pos a).le] using congrArg ENNReal.toReal e'
  · obtain ⟨x, hx, hx'⟩ := hc u hu
    refine ⟨x, hx, ?_⟩
    change (f (x⁻¹ * u)).val ∈ congrK n K m at hx'
    rw [ef] at hx'
    exact hx'

lemma exists_iwahori_cover (a : Fin n → Kˣ)
    (ha : Monotone fun i ↦ ‖(a i : K)‖) (hm : 0 < m) :
    ∃ t : Finset N, (t.card : ℝ) = (borelDelta a)⁻¹ ∧
      (∀ x ∈ t, x.val ∈ congrK n K m) ∧
      ∀ h ∈ congrK n K m, ∃ x ∈ t, ∃ h' ∈ congrK n K m,
        h * diag a = x.val * diag a * h' := by
  obtain ⟨t, e, ht, hc⟩ := exists_upper_reps a ha m
  refine ⟨t, e, ht, fun h hh ↦ ?_⟩
  obtain ⟨u, p, hu, hp, rfl⟩ := (Blocks.ones n).iwahori_unipotent_mul_lower hm hh
  obtain ⟨x, hx, hx'⟩ := hc u hu
  have hy : (diag a)⁻¹ * p.val * diag a ∈ congrK n K m := by
    rw [← map_inv, show diag a = (diag a⁻¹)⁻¹ by simp]
    apply (Blocks.ones n).contract_lower p.prop hp
    intro i j hij
    simp only [Pi.inv_apply, Units.val_inv_eq_inv_val, norm_inv]
    exact inv_anti₀ (norm_pos_iff.mpr (a j).ne_zero)
      (ha (by simpa using hij))
  exact ⟨x, hx, _, (congrK ..).mul_mem hx' hy, by group⟩

variable (n K)

lemma exists_cartan_cover :
    ∃ C : ℝ, 0 < C ∧ ∀ a : Fin n → Kˣ, Monotone (fun i ↦ ‖(a i : K)‖) →
      ∃ t : Finset G, (t.card : ℝ) ≤ C * (borelDelta a)⁻¹ ∧
        (∀ x ∈ t, x ∈ maxK n K) ∧
        ∀ k ∈ maxK n K, ∃ x ∈ t, ∃ k' ∈ maxK n K, k * diag a = x * diag a * k' := by
  classical
  obtain ⟨s, hs, hc, -⟩ := exists_reps (maxK n K) (congrK n K 1)
    (isCompact_maxK ..) (isOpen_congrK ..)
  obtain ⟨x₀, hx₀, -⟩ := hc 1 (Subgroup.one_mem _)
  refine ⟨s.card, Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x₀, hx₀⟩), fun a ha ↦ ?_⟩
  obtain ⟨t, ht, hu, hv⟩ := exists_iwahori_cover a ha one_pos
  refine ⟨(s ×ˢ t).image (fun p ↦ p.1 * p.2.val), ?_, ?_, fun k hk ↦ ?_⟩
  · rw [← ht, ← Nat.cast_mul, ← Finset.card_product]
    exact Nat.cast_le.mpr Finset.card_image_le
  · intro x hx
    obtain ⟨⟨y, u⟩, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hy, hu'⟩ := Finset.mem_product.mp hp
    exact (maxK ..).mul_mem (hs y hy) (congrK_le_maxK (hu u hu'))
  · obtain ⟨y, hy, hy'⟩ := hc k hk
    obtain ⟨u, hu', k', hk', he⟩ := hv _ hy'
    exact ⟨y * u.val, Finset.mem_image.mpr
      ⟨(y, u), Finset.mem_product.mpr ⟨hy, hu'⟩, rfl⟩, k', congrK_le_maxK hk',
      by rw [mul_assoc, mul_assoc, ← mul_assoc u.val, ← he, ← mul_assoc, mul_inv_cancel_left]⟩

lemma cartan_volume_bound [MeasurableSpace K] [BorelSpace K]
    (μ : Measure G) [IsHaarMeasure μ] :
    ∃ C : ℝ, 0 < C ∧ ∀ a : Fin n → Kˣ, Monotone (fun i ↦ ‖(a i : K)‖) →
      μ ((maxK n K : Set G) * {diag a} * (maxK n K : Set G))
      ≤ ENNReal.ofReal (C * (borelDelta a)⁻¹) := by
  obtain ⟨C, hC, hc⟩ := exists_cartan_cover n K
  have hK : 0 < μ (maxK n K) :=
    measure_pos_of_mem_nhds μ ((isOpen_maxK ..).mem_nhds (Subgroup.one_mem _))
  have hk : μ (maxK n K) ≠ ∞ := (isCompact_maxK ..).measure_lt_top.ne
  refine ⟨C * (μ (maxK n K)).toReal, mul_pos hC (ENNReal.toReal_pos hK.ne' hk), fun a ha ↦ ?_⟩
  obtain ⟨t, ht, -, hv⟩ := hc a ha
  let W (x : G) := ((x * diag a)⁻¹ * ·) ⁻¹' (maxK n K : Set G)
  calc
    _ ≤ μ (⋃ x ∈ t, W x) := by
      apply measure_mono
      rintro _ ⟨_, ⟨k, h, _, (rfl : _ = _), rfl⟩, y, hy, rfl⟩
      obtain ⟨x, hx, z, hz, e⟩ := hv k h
      refine Set.mem_iUnion₂.mpr ⟨x, hx, ?_⟩
      change _ * (k * diag a * y) ∈ maxK n K
      rw [e, mul_assoc (x * _), inv_mul_cancel_left]
      exact (maxK ..).mul_mem hz hy
    _ ≤ ∑ x ∈ t, μ (W x) := measure_biUnion_finset_le _ _
    _ ≤ _ := by
      have hw (x) : μ (W x) = μ (maxK n K) := measure_preimage_mul μ _ _
      simp only [hw, Finset.sum_const, nsmul_eq_mul]
      rw [mul_right_comm C, ENNReal.ofReal_mul' ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hk, ← ENNReal.ofReal_natCast]
      gcongr

end OAI.NumberTheory.Langlands.MGL
