module

public import OAI.NumberTheory.Langlands.UnitFiltration
public import OAI.NumberTheory.Langlands.MulHaar
import OAI.NumberTheory.Langlands.ResRing
import OAI.NumberTheory.Langlands.MulHaarFinite

/-!
# Volumes of higher units

The step Uₙ→Uₙ/Uₙ₊₁ via 1 + πⁿ(a−1) with parameter residue class of a,
excluding a=0 (mod π) if n=0.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands
open _root_.MeasureTheory Set

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

private def aff (n : ℕ) (a : integers K) : K :=
  1 + (uniformizer K : K)^n * (a - 1 : K)

private lemma bound (n : ℕ) (a : integers K) :
    ‖aff n a - 1‖ ≤ ‖(uniformizer K : K)‖^n := by
  rw [aff, add_sub_cancel_left, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) (integers.norm_le_one (a - 1))

private lemma test {x : Kˣ} {n : ℕ} :
    x ∈ unitFiltration K n ↔ ‖(x : K)‖ = 1 ∧ ‖(x : K) - 1‖ ≤ ‖(uniformizer K : K)‖^n := by
  rw [mem_unitFiltration, ← ordRadius_natCast, ← ordRadius_ord (x.val - 1),
    (ordRadius_strictAnti K).le_iff_ge]

private lemma good (n : ℕ) (a : integers K) :
    ‖aff n a‖ = 1 ↔ (n = 0 → integers.reduce K 1 a ≠ 0) := by
  by_cases h : n = 0
  · subst n
    have e : integers.reduce K 1 a = 0 ↔ ‖(a : K)‖ < 1 := by
      rw [integers.reduce, Ideal.Quotient.eq_zero_iff_mem, pow_one, integers.mem_maximalIdeal]
    rw [show aff 0 a = a by simp [aff]]
    simp [Ne, e, (integers.norm_le_one a).ge_iff_eq]
  · have l : ‖aff n a + -1‖ < ‖(-1 : K)‖ := by
      rw [← sub_eq_add_neg, norm_neg, norm_one]
      exact (bound n a).trans_lt (pow_lt_one₀ (norm_nonneg _) (norm_uniformizer_lt_one K) h)
    simp [h, IsUltrametricDist.norm_eq_of_add_norm_lt_max (lt_max_of_lt_right l)]

private lemma param {n : ℕ} {x : Kˣ} (h : x ∈ unitFiltration K n) :
    ∃ a : integers K, aff n a = x := by
  let p := (uniformizer K : K)
  have hp : p ≠ 0 := (uniformizer K).ne_zero
  have b : ((x : K)-1) / p^n ∈ integers K := by
    rw [mem_integers, norm_div, norm_pow, div_le_one (by positivity)]
    exact (test.mp h).2
  refine ⟨1 + ⟨_, b⟩, ?_⟩
  change 1 + p^n * (1 + ((x : K)-1) / p^n - 1) = x
  field_simp; ring

private lemma rel {n : ℕ} {a b : integers K} {x y : Kˣ}
    (ex : aff n a = x) (ey : aff n b = y) (hx : ‖(x : K)‖ = 1) (hy : ‖(y : K)‖ = 1) :
    x⁻¹ * y ∈ unitFiltration K (n+1) ↔ integers.reduce K 1 a = integers.reduce K 1 b := by
  have e : (x⁻¹ * y).val - 1 =
      -((x : K)⁻¹ * ((uniformizer K : K)^n * ((a : K) - b))) := by
    have d : (uniformizer K : K)^n * ((a : K) - b) = (x : K) - y := by
      rw [← ex, ← ey]; unfold aff; ring
    simp [d, mul_sub]
  have p := (uniformizer K).ne_zero
  rw [test, and_iff_right (by simp [hx, hy]), e, norm_neg, norm_mul, norm_mul, norm_inv, hx,
    inv_one, one_mul, norm_pow, pow_succ, mul_le_mul_iff_right₀ (by positivity),
    integers.reduce_eq_iff_dist, pow_one, ← dist_eq_norm]
  rfl

variable (K) [MeasurableSpace K] [BorelSpace K]

lemma mulHaar_unitFiltration_step (n : ℕ) :
    (mulHaar K).real (unitFiltration K n) =
      (if n = 0 then (resCard K : ℝ)-1 else resCard K) *
        (mulHaar K).real (unitFiltration K (n+1)) := by
  classical
  let S := {i : ResRing K 1 | n = 0 → i ≠ 0}
  let := Fintype.ofFinite S
  choose a ha using fun i : S => integers.reduce_surjective K 1 i
  have g i : ‖aff n (a i)‖ = 1 := (good ..).mpr (by rw [ha]; exact i.property)
  let r i : Kˣ := Units.mk0 (aff n (a i)) (norm_ne_zero_iff.mp (by rw [g]; simp))
  let U := unitFiltration K (n+1)
  let A i := ((r i)⁻¹ * ·) ⁻¹' (U : Set Kˣ)
  have union : (unitFiltration K n : Set Kˣ) = ⋃ i, A i := by
    refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun i x hx => ?_)
    · obtain ⟨b, eb⟩ := param hx
      have nx := (test.mp hx).1
      let i : S := ⟨integers.reduce K 1 b, (good ..).mp (eb.symm ▸ nx)⟩
      apply mem_iUnion.mpr
      exact ⟨i, (rel (x := r i) rfl eb (g i) nx).mpr (ha i)⟩
    · have hi : r i ∈ unitFiltration K n := test.mpr ⟨g i, bound ..⟩
      rw [← mul_inv_cancel_left (r i) x]
      exact (unitFiltration K n).mul_mem hi (unitFiltration_antitone K n.le_succ hx)
  have disj : Pairwise (Function.onFun Disjoint A) := by
    intro i j ne
    refine disjoint_left.mpr fun x h k => ne (Subtype.ext ?_)
    have h' : (r i)⁻¹ * x / ((r j)⁻¹ * x) ∈ U := U.div_mem h k
    rw [mul_div_mul_right_eq_div, div_inv_eq_mul] at h'
    rw [← ha, ← ha]
    exact (rel rfl rfl (g i) (g j)).mp h'
  have card : (Fintype.card S : ℝ) = ite (n=0) ((resCard K : ℝ)-1) (resCard K) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    split_ifs with h
    · rw [show S = {0}ᶜ from by ext; simp [S, h], ncard_compl,
        ncard_singleton, ResRing.card, pow_one, Nat.cast_sub (one_lt_resCard K).le, Nat.cast_one]
    · rw [show S = univ from by ext; simp [S, h], ncard_univ, ResRing.card, pow_one]
  have eq i : mulHaar K (A i) = mulHaar K U := measure_preimage_mul ..
  have meas i : MeasurableSet (A i) :=
    (isOpen_unitFiltration K _).measurableSet.preimage (by fun_prop)
  have fin i : mulHaar K (A i) ≠ ⊤ :=
    by rw [eq]; exact (isCompact_unitFiltration K _).measure_lt_top.ne
  rw [union, measureReal_iUnion_fintype disj meas fin, ← card]
  simp [Measure.real, eq, U]

lemma mulHaar_real_unitFiltration_zero :
    (mulHaar K).real (unitFiltration K 0) = 1 := by
  have e : unitFiltration K 0 = localUnit K := by
    ext; rw [mem_unitFiltration_zero, mem_localUnit]
  rw [e, Measure.real, mulHaar_localUnit, ENNReal.toReal_one]

lemma mulHaar_real_unitFiltration (n : ℕ) :
    ((resCard K : ℝ)^(n+1) - (resCard K : ℝ)^n) *
      (mulHaar K).real (unitFiltration K (n+1)) = 1 := by
  induction n with
  | zero =>
    simpa [mulHaar_real_unitFiltration_zero] using (mulHaar_unitFiltration_step K 0).symm
  | succ n ih =>
    rw [mulHaar_unitFiltration_step, ite_eq_right n.succ_ne_zero] at ih
    rw [← ih, pow_succ, pow_succ]
    ring

end OAI.NumberTheory.Langlands
