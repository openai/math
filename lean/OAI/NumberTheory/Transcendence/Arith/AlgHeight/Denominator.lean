module

public import OAI.NumberTheory.Transcendence.Basic
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic
public import OAI.NumberTheory.Transcendence.Arith.Place.Product
public import OAI.NumberTheory.Transcendence.Arith.Gauge.NF
import OAI.NumberTheory.Transcendence.Arith.Place.Budget
import OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws

/-!
# Choosing absolute homogeneous coordinates with integral values

In particular this gives small denominators, when they can be taken in the
algebraic closure. Uses the number-field scalar cover lemma, powering first
to absorb the loss.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Gauge Real

section

universe u
variable [ScalarCover.{u}] {ι : Type*}

lemma absolute_scalar {K : Type u} [Field K] [NumberField K]
    {R : Place K → ℝ} (hR : Light R)
    (hr : ∀ w : Place K, ¬w.IsInf → ∃ a, w.abv a = exp (R w))
    (hpos : 0 < mean R)
    {L : Type*} [Field L] [IsAlgClosed L] (i : K →+* L) :
    ∃ d : L, d ≠ 0 ∧ ∀ v : Emb L, v.abv d ≤ exp (R (v.comap i).place) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (fieldLoss K / mean R))
  obtain ⟨hn, hm⟩ := max_lt_iff.mp hn
  have hn' : 0 < n := by exact_mod_cast hn
  obtain ⟨a, ha, h⟩ := ScalarCover.cover (hR.const_mul n)
    (fun w hw ↦ by
      obtain ⟨b, hb⟩ := hr w hw
      exact ⟨b ^ n, by rw [map_pow, hb, exp_nat_mul]⟩)
    (by rw [mean_mul _ hR]; exact (div_le_iff₀ hpos).mp hm.le) _ Function.hasFiniteSupport_zero
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (i a) hn'
  refine ⟨d, ?_, fun v ↦ le_of_pow_le_pow_left₀ hn'.ne' (exp_pos _).le ?_⟩
  · rintro rfl
    rw [zero_pow hn'.ne'] at hd
    exact ((map_ne_zero i).mpr ha) hd.symm
  · rw [← map_pow, hd, ← exp_nat_mul]
    simpa only [Emb.place_abv, sub_zero] using! h (v.comap i).place


variable {L : Type u} [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L] [IsAlgClosed L]

/-- Scale into controlled projective coordinates. -/
lemma exists_absolute_coordinates {x : ι → L} (hx : (Set.range x).Finite)
    {a : ℝ} (ha : projectiveHeight x < a) :
    ∃ d : L, d ≠ 0 ∧ ∀ (v : Emb L) (j : ι), v.abv (d * x j) ≤ exp (v.arch a) := by
  by_cases hx0 : x = 0
  · subst x
    exact ⟨1, one_ne_zero, fun v j ↦ by simpa using (exp_pos (v.arch a)).le⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx0
  have : Nonempty ι := ⟨j⟩
  let K := jointField x
  let y := jointRep x
  have : NumberField K := numberField_jointField hx
  have hy : (Set.range y).Finite := finiteRange_jointRep hx
  have hy0 : y ≠ 0 := Function.ne_iff.mpr ⟨j, fun h ↦ hj (congrArg Subtype.val h)⟩
  have hm : HasMean (fun w : Place K ↦ log (w.abvMax y)) (projectiveHeight x) := by
    refine ⟨Place.hasFiniteSupport_log_abvMax hy, ?_⟩
    rw [projectiveHeight_joint hx, Place.logHeight_eq _ hy]
    rfl
  have hR := (hasMean_arch a).sub hm

  let i := algebraMap K L
  obtain ⟨d, hd, h⟩ := absolute_scalar hR.light (fun w hw ↦ by
    obtain ⟨j, hj⟩ := w.exists_eq_abvMax hy
    refine ⟨(y j)⁻¹, ?_⟩
    simp [arch, hw, hj, exp_neg, exp_log (w.abvMax_pos hy hy0)])
    (by rw [hR.eq]; exact sub_pos.mpr ha) i
  refine ⟨d, hd, fun v j ↦ ?_⟩
  let w := (v.comap i).place
  have he : arch w a = v.arch a := by simp [w, arch, Place.IsInf, Emb.arch]
  have hu : v.abv (x j) ≤ exp (log (w.abvMax y)) := by
    refine le_trans ?_ ((w.le_abvMax hy j).trans (le_exp_log _))
    unfold w
    rw [Emb.place_abv]
    exact le_rfl
  have hd' : v.abv d ≤ exp (arch w a - log (w.abvMax y)) := h v
  simpa only [sub_add_cancel, he] using v.abv_mul_le hd' hu


lemma exists_absolute_denom {x : ι → L} (hx : (Set.range x).Finite)
    {a : ℝ} (ha : affineHeight x < a) :
    ∃ d : L, d ≠ 0 ∧
      (IsIntegral ℤ d ∧ ∀ σ : L →+* ℂ, ‖σ d‖ ≤ exp a) ∧
      ∀ i, IsIntegral ℤ (d * x i) ∧ ∀ σ : L →+* ℂ, ‖σ (d * x i)‖ ≤ exp a := by
  obtain ⟨d, hd, h⟩ := exists_absolute_coordinates (finiteRange_option hx 1) ha
  have H (y : L) (hy : ∀ v : Emb L, v.abv y ≤ exp (v.arch a)) :
      IsIntegral ℤ y ∧ ∀ σ : L →+* ℂ, ‖σ y‖ ≤ exp a :=
    ⟨(Emb.isIntegral_iff y).mpr fun v hv ↦ by simpa [Emb.arch, hv] using hy v,
      fun σ ↦ hy ⟨none, σ⟩⟩
  exact ⟨d, hd, H _ (fun v ↦ by simpa using h v none), fun i ↦ H _ (fun v ↦ h v (some i))⟩

end

lemma exists_denom_qbar [ScalarCover.{0}] {ι : Type*} [Finite ι] (x : ι → qbar) :
    ∃ d : qbar, d ≠ 0 ∧ IsIntegral ℤ d ∧
      (∀ σ : qbar →+* ℂ, ‖σ d‖ ≤ exp (affineHeight x + 1)) ∧
      (∀ i, IsIntegral ℤ (d * x i)) := by
  obtain ⟨d, hd, ⟨hi, hn⟩, h⟩ := exists_absolute_denom (Set.finite_range x)
    (lt_add_of_pos_right _ zero_lt_one)
  exact ⟨d, hd, hi, hn, fun i ↦ (h i).1⟩

end OAI.NumberTheory.Transcendence.Arith
