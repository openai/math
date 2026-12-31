module

public import OAI.NumberTheory.Langlands.LocalWeil.ClassPolar

/-!
# Sheet coordinates for multiplicative Haar
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace LocalWeil

open _root_.MeasureTheory Set TimeGroup ArithmeticGeometry.Langlands.ArchKernel Function
open scoped ENNReal

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]

variable (K) in
def realPos (x : ℝ) := localScale K (.ofAdd x)
variable (K) in
def realNeg (x : ℝ) := -realPos K x

@[fun_prop] lemma continuous_realPos : Continuous (realPos K) :=
  (map_continuous (localScale K)).comp continuous_ofAdd

@[fun_prop] lemma continuous_realNeg : Continuous (realNeg K) := by
  have e : realNeg K = fun x => (-1 : Kˣ) * realPos K x := by
    funext; simp [realNeg]
  rw [e]; fun_prop

variable [MeasurableSpace K] [BorelSpace K]

omit [IsArch K] in
private lemma normalized (μ : Measure Kˣ) (hi : ∀ a, μ.map (a * ·) = μ)
    (ht : μ.map (fun a => (localTime K a).toAdd) = volume) :
    μ = mulHaar K := by
  have : μ.IsMulLeftInvariant := ⟨hi⟩
  apply eq_mulHaar
  rw [← Measure.map_apply (by fun_prop) measurableSet_Icc, ht, Real.volume_Icc]
  norm_num


lemma haar_complex (h : absDegree K = 2) :
    (kappa Circle).map (classArith K ∘ sheet K) = mulHaar K := by
  apply normalized
  · intro a
    obtain ⟨z,rfl⟩ := (classArith_sheet_bijective h).2 a
    rw [Measure.map_map (by fun_prop) (by fun_prop),
      show ((classArith K ∘ sheet K) z * ·) ∘ (classArith K ∘ sheet K) =
          (classArith K ∘ sheet K) ∘ (z * ·) by ext; simp,
      ← Measure.map_map (by fun_prop) (by fun_prop), map_mul_left_eq_self]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def,localTime_classArith_arch,ntime_sheet]
  change Measure.map (Multiplicative.toAdd ∘ Prod.fst) _ = _
  rw [kappa, ← Measure.map_map preserving_toAdd.measurable measurable_fst]
  simp [preserving_toAdd.map_eq]

omit [IsArch K] in
private lemma shift (a : Kˣ) (f g : ℝ → Kˣ) (hf : Measurable f) (hg : Measurable g)
    (t : Multiplicative ℝ) (h : ∀ x, a * f x = g (t.toAdd + x)) :
    (volume.map f).map (a * ·) = volume.map g := by
  rw [Measure.map_map (by fun_prop) hf, show (a * ·) ∘ f = g ∘ (t.toAdd + ·) from funext h,
    ← Measure.map_map hg (by fun_prop), map_add_left_eq_self]

lemma haar_real (h : absDegree K = 1) :
    (2 : ℝ≥0∞)⁻¹ • (volume.map (realPos K) + volume.map (realNeg K)) = mulHaar K := by
  apply normalized
  · intro a
    rw [Measure.map_smul _ (by fun_prop), Measure.map_add _ _ (by fun_prop)]
    congr 1
    obtain ⟨t,ht⟩ : ∃ t, a = localScale K t ∨ a = -localScale K t :=
      ⟨_,eq_localScale_or_neg h a⟩
    rcases ht with rfl|rfl
    · congr 1 <;> exact shift _ _ _ (by fun_prop) (by fun_prop) t
        (by simp [realNeg,realPos])
    · rw [add_comm]
      congr 1 <;> exact shift _ _ _ (by fun_prop) (by fun_prop) t
        (by simp [realNeg,realPos])
  rw [Measure.map_smul _ (by fun_prop), Measure.map_add _ _ (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def,realPos,realNeg,localTime_neg_unit,localTime_localScale,
    show ∀ x : ℝ, (Multiplicative.ofAdd x).toAdd = x from fun _ => rfl]
  rw [Measure.map_id',← two_smul ℝ≥0∞,smul_smul, ENNReal.inv_mul_cancel (by simp) (by simp),
    one_smul]

end OAI.NumberTheory.Langlands.LocalWeil
