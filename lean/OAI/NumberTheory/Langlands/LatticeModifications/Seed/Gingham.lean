module

public import OAI.NumberTheory.Langlands.LatticeModifications.SimplexVolume
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith

/-!
# Shifted slope grid with exact counting inequality

The seed slopes may be restricted to a simplex shell.
Average over a period, then cut down to the ceiling of the
expected point count.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Seed

open MeasureTheory Set
open scoped Finset ENNReal

variable {ι : Type*} [Fintype ι] {p v : ι → ℝ} {a b : ℝ}

structure Gingham (v : ι → ℝ) (a b : ℝ) (p : ι → ℝ) where
  slopes : Finset (ι → ℝ)
  mem : ∀ x ∈ slopes, x ∈ simplex v a ∧ b ≤ v ⬝ᵥ x
  sep : ∀ x ∈ slopes, ∀ y ∈ slopes, ∀ i, x i ≠ y i → p i ≤ |x i - y i|
  low : simplexVol v a - simplexVol v b ≤ #slopes * ∏ i, p i
  high : #slopes * ∏ i, p i ≤ simplexVol v a + ∏ i, p i


private lemma overlay {J : Type*} [Fintype J] (g : J → ι → ℝ) {Q E : Set (ι → ℝ)}
    (hQ : MeasurableSet Q) (hE : MeasurableSet E)
    (cover : ∀ x ∈ E, ∃ j, -g j + x ∈ Q) :
    ∃ (z : ι → ℝ) (t : Finset J), (∀ j ∈ t, g j + z ∈ E) ∧
      volume E ≤ #t * volume Q := by
  classical
  let A j := Q ∩ (g j + ·) ⁻¹' E
  have m j : MeasurableSet (A j) := hQ.inter (hE.preimage (by fun_prop))
  let T x : Finset J := {j | x ∈ A j}
  obtain ⟨_,⟨z,rfl⟩,max⟩ := (range T).exists_max_image Finset.card (toFinite _) (range_nonempty _)
  refine ⟨z,T z,fun j hj => (Finset.mem_filter.mp hj).2.2,?_⟩
  calc
    _ ≤ volume (⋃ j, (-g j + ·) ⁻¹' (A j)) := by
      apply measure_mono
      intro x hx
      obtain ⟨j,h⟩ := cover x hx
      exact mem_iUnion.mpr ⟨j,h,by simpa⟩
    _ ≤ _ := measure_iUnion_fintype_le ..
    _ = ∫⁻ x, ∑ j, (A j).indicator (fun _ => (1:ℝ≥0∞)) x := by
      rw [lintegral_finsetSum _ (fun j _ => measurable_const.indicator (m j))]
      simp [measure_preimage_add,lintegral_indicator,m]
    _ ≤ ∫⁻ x, Q.indicator (fun _ => (#(T z):ℝ≥0∞)) x := by
      apply lintegral_mono
      intro x
      by_cases h : x ∈ Q
      · rw [indicator_of_mem h]
        simpa [T,Finset.card_filter,indicator] using
          (Nat.cast_le (α := ℝ≥0∞)).mpr (max _ (mem_range_self x))
      · simp [indicator,A,h]
    _ = _ := by simp [lintegral_indicator hQ]

lemma volume_band (hv : ∀ i, 0 < v i) (hb : b ≤ a) :
    volume.real (simplex v a \ simplex v b) = simplexVol v a - simplexVol v b := by
  rw [measureReal_sdiff (simplex_mono v hb) (measurableSet_simplex ..)
    (by rw [volume_simplex hv]; exact ENNReal.ofReal_ne_top),
    volume_real_simplex hv, volume_real_simplex hv]

lemma band_nonneg (hv : ∀ i, 0 < v i) (hb : b ≤ a) :
    0 ≤ simplexVol v a - simplexVol v b := by
  rw [← volume_band hv hb]
  exact measureReal_nonneg

lemma gingham (hv : ∀ i, 0 < v i) (hb : b ≤ a) (hp : ∀ i, 0 < p i) :
    Nonempty (Gingham v a b p) := by
  classical
  let N i := ⌊a / v i / p i⌋₊ + 1
  let g (j : ∀ i, Fin (N i)) i := ((j i).val:ℝ) * p i
  obtain ⟨z,T,hT,c⟩ := overlay g (measurableSet_Icc (a := 0) (b := p))
    ((measurableSet_simplex v a).diff (measurableSet_simplex v b)) (by
      intro x hx
      let j i : Fin (N i) := ⟨⌊x i / p i⌋₊,
        Nat.lt_succ_of_le (Nat.floor_le_floor
          (div_le_div_of_nonneg_right (coord_lt_of_mem_simplex hv hx.1 i).le (hp i).le))⟩
      refine ⟨j, ?_, ?_⟩ <;> intro i <;> simp only [Pi.add_apply,Pi.neg_apply,g,j,Pi.zero_apply]
      · linarith [(le_div_iff₀ (hp i)).mp
          (Nat.floor_le (div_nonneg (hx.1.1 i) (hp i).le))]
      · linarith [(div_lt_iff₀ (hp i)).mp (Nat.lt_floor_add_one (x i / p i))])
  let cell := ∏ i, p i
  have hp' : 0 < cell := Finset.prod_pos fun i _ => hp i
  rw [Real.volume_Icc_pi] at c
  simp only [Pi.zero_apply,sub_zero] at c
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (hp i).le)] at c
  replace c := ENNReal.toReal_mono (by finiteness) c
  rw [← measureReal_def,volume_band hv hb,ENNReal.toReal_mul,ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal hp'.le] at c
  obtain ⟨S,hS,e⟩ := Finset.exists_subset_card_eq (Nat.ceil_le.mpr ((div_le_iff₀ hp').mpr c))
  have inj : Function.Injective (fun j => g j + z) := by
    intro j j' h
    funext i
    have he := congrFun (add_right_cancel h) i
    exact Fin.ext (Nat.cast_injective (mul_right_cancel₀ (hp i).ne' he))
  refine ⟨⟨S.image (fun j => g j + z), ?_, ?_, ?_, ?_⟩⟩
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨m,n⟩ := hT j (hS hj)
    exact ⟨m,not_lt.mp fun h => n ⟨m.1,h⟩⟩
  · intro x hx y hy i
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hy
    simp only [Pi.add_apply,g,add_sub_add_right_eq_sub]
    intro ne
    rw [← sub_mul,abs_mul,abs_of_pos (hp i)]
    apply le_mul_of_one_le_left (hp i).le
    rcases lt_trichotomy (j i).val (k i).val with lt | e | lt
    · apply le_trans _ (neg_le_abs _)
      rw [neg_sub,le_sub_iff_add_le,add_comm]
      exact_mod_cast lt
    · exact (ne (by rw [e])).elim
    · apply le_trans _ (le_abs_self _)
      apply le_sub_iff_add_le.mpr
      rw [add_comm]
      exact_mod_cast lt
  · rw [Finset.card_image_of_injective _ inj,e]
    exact (div_le_iff₀ hp').mp (Nat.le_ceil _)
  · rw [Finset.card_image_of_injective _ inj,e]
    have h := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one
      (div_nonneg (band_nonneg hv hb) hp'.le)).le hp'.le
    rw [add_mul,div_mul_cancel₀ _ hp'.ne',one_mul] at h
    exact h.trans (add_le_add_left (sub_le_self _ (simplexVol_nonneg hv _)) _)

end OAI.NumberTheory.Langlands.LatticeModifications.Seed
