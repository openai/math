module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels.ShiftedMeasurements
public import OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels.MatrixTransport
import OAI.NumberTheory.Transcendence.Schanuel.Register.RoundingBounds
import OAI.NumberTheory.Transcendence.Schanuel.Register.Windows

/-!
# Rounding estimates for measurement transport

The auxiliary-radix action retains the image and preimage estimates for integral
matrices. Subpower-sized entries give negligible errors directly. For larger entries,
the error remains in low binary digits and is absorbed by the step bounds.
-/

public noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels

open OAI.NumberTheory (rescaleZMod rescaleZMod_intCast)

open OAI.NumberTheory.Transcendence.Schanuel
open OAI.Analysis Matrix Filter OAI.NumberTheory.Transcendence.Schanuel.Growth
open LimitState MovingFlags WeightCut
open scoped Alphabet

attribute [local instance] DigitScale.Facts.of_estimates

variable {ι I J : Type} [Fintype I] [Fintype J]

section

variable {n : ℕ}

private def err (m : ℕ) (x : ZMod n) : ℝ :=
  (n : ℝ) / m * -Int.fract ((m : ℝ) / n * x.val)

private lemma err_sum [NeZero n] (m : ℕ) [NeZero m]
    (f : J → ℤ) (x : J → ZMod n) :
    rescaleZMod n (∑ j, (f j : ZMod m) * rescaleZMod m (x j)) - (∑ j, (f j : ZMod n) * x j) =
      (↑⌊∑ j, f j * err m (x j)⌋ : ZMod n) := by
  let k (j : J) := ⌊(m : ℝ) / n * (x j).val⌋
  let a : ℤ := ∑ j, f j * k j
  let b : ℤ := ∑ j, f j * (x j).val
  have ea : (∑ j, (f j : ZMod m) * rescaleZMod m (x j)) = a := by simp [rescaleZMod, a, k]
  have eb : (∑ j, (f j : ZMod n) * x j) = b := by simp [b]
  rw [ea, eb, rescaleZMod_intCast, ← Int.cast_sub, ← Int.floor_sub_intCast]
  have term (j : J) :
      (n : ℝ) / m * (f j * (k j : ℝ)) - f j * (x j).val =
        f j * err m (x j) := by
    have he : err m (x j) = (n : ℝ) / m * k j - (x j).val := by
      rw [err, Int.fract, neg_sub, mul_sub]
      congr 1
      have hn := Nat.pos_of_ne_zero (NeZero.ne n)
      have hm := Nat.pos_of_ne_zero (NeZero.ne m)
      field_simp
    rw [he]
    ring
  simp only [a, b, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Finset.mul_sum,
    ← Finset.sum_sub_distrib, term]

end

variable (L : ℕ) [Fact L.Prime]

open DigitScale.Check

private lemma err_speck (T : DigitScale ι) (b : ι → ℕ)
    {X : ι → Type} (x : ∀ i, X i → Bits (b i)) :
    SubpowerBound T (fun i z ↦ err (L ^ depth L (b i)) (x i z)) := by
  apply SubpowerBound.of_bound (L : ℝ)
  intro i z
  rw [err, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by positivity),
    abs_of_nonneg (Int.fract_nonneg _)]
  refine (mul_le_of_le_one_right (by positivity) (Int.fract_lt_one _).le).trans ?_
  have := Fact.out (p := L.Prime) |>.pos
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact_mod_cast (lt_pow_depth_mul L _).le

section

variable (T : DigitScale ι) (b s : ι → ℕ) (hs : ∀ i, s i ≤ b i)
include hs

private lemma thin_cut_err (f : ι → J → ℤ)
    (hf : ∀ j, T.K.log.Sub (seqGerm T.U (fun i ↦ (f i j : ℝ) / 2 ^ s i)))
    {X : ι → Type} (x : ∀ i, X i → J → Bits (b i)) :
    T.Thin (fun i z ↦ Bits.cut (s i) (b i - s i)
      (rescaleZMod (2 ^ b i) (∑ j, (f i j : R L (b i)) * rescaleZMod _ (x i z j)) -
        ∑ j, (f i j : Bits (b i)) * x i z j)) := by
  have H : SubpowerBound T (fun i z ↦
      (∑ j, (f i j : ℝ) * err (L ^ depth L (b i)) (x i z j)) / 2 ^ s i) := by
    simp only [Finset.sum_div]
    refine SubpowerBound.sum Finset.univ fun j ↦
      ((SubpowerBound.const _ (hf j)).mul (err_speck L T b (fun i z ↦ x i z j))).congr ?_
    intro i z
    rw [div_mul_eq_mul_div]
  apply (H.floor.thin.comp_left fun i a ↦ (a : Bits (b i - s i))).congr
  intro i z
  rw [err_sum]
  exact (Bits.cut_rd (Nat.add_sub_of_le (hs i)).le _).symm

lemma thin_cut_error (M : ι → Matrix J I ℤ)
    (hM : ∀ j k, T.K.log.Sub (seqGerm T.U (fun i ↦ (M i j k : ℝ) / 2 ^ s i))) :
    T.Thin (fun i x ↦ ComplexDigits.cut (s i) (b i - s i)
      (approximateAction ((M i).map (Int.castRingHom (R L (b i)))) x -
        ComplexDigits.iAct (b i) (M i)ᵀ x)) := by
  apply Scale.Thin.pi
  intro k
  have h := thin_cut_err L T b s hs (fun i j ↦ M i j k) (fun j ↦ hM j k)
      (X := fun i ↦ ComplexDigits (b i) J)
  exact (h (fun _ x j ↦ (x j).1)).pair (h (fun _ x j ↦ (x j).2))

end

lemma near_integral (T : DigitScale ι) (b : ι → ℕ)
    (M : ι → Matrix J I ℤ) (hM : T.K.log.All .sub (matrixGerm T.U M)) :
    T.Near (fun i ↦ approximateAction ((M i).map (Int.castRingHom (R L (b i)))))
      (fun i ↦ ComplexDigits.iAct (b i) (M i)ᵀ) := by
  have H (j k) : T.K.log.Sub (seqGerm T.U (fun i ↦ (M i j k : ℝ))) :=
    (hM j k).map (fun x ↦ (x : ℝ)) (by simp [Int.norm_eq_abs])
  apply (thin_cut_error L T b (fun _ ↦ 0) (fun _ ↦ Nat.zero_le _) M
    (fun j k ↦ by simpa using H j k)).congr
  exact fun _ _ ↦ funext fun _ ↦ Prod.ext (Bits.cut_self _) (Bits.cut_self _)

variable [DecidableEq I] [DecidableEq J]

lemma sub_of_arrowDial
    {u : Ultrafilter ι} {K S : LogScale u} {d : WeightScale K}
    {X : Profile u I} {Y : Profile u J} {M : ι → Matrix J I ℤ}
    (ha : X.ScaledArrow d S Y (matrixGerm u M)) {t : ℕ}
    (ht : ∀ j, Y.wt j ≤ t) (j k) :
    K.log.Sub (seqGerm u (fun i ↦ (M i j k : ℝ) / 2 ^ radius t (K.height i))) := by
  have h := (ha.swing (dial K)).bound j k
  rw [WeightScale.turn_apply, Units.val_inv_eq_inv_val, inv_pow, dial_pow, dial_pow] at h
  apply h.mono
  apply Germ.coe_le.mpr
  refine Eventually.of_forall fun i ↦ ?_
  change ‖(M i j k : ℝ) / 2 ^ radius t (K.height i)‖ ≤
    ‖((2:ℂ) ^ radius (Y.wt j) (K.height i))⁻¹ * (M i j k : ℂ) *
      (2:ℂ) ^ radius (X.wt k) (K.height i)‖
  rw [norm_mul, norm_mul, norm_inv, norm_div, norm_pow, norm_pow, norm_pow, Real.norm_ofNat,
    Complex.norm_ofNat, Complex.norm_intCast, Real.norm_eq_abs, ← div_eq_inv_mul]
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ one_le_two))
  have := radius_mono (ht j) (K.height i)
  gcongr
  exact one_le_two

/-! ## Measurement consequences -/

namespace Fits

variable [StateSpace.Facts] {B : ScaledFamily ι} {K S : LogScale B.U} {N r : ℕ} {η : ℝ}
variable (h : Fits B K N r) (F : Measurement B K S N r η)
variable {d : WeightScale K} {X : Profile B.U I} {Y : Profile B.U J}
variable {M : ι → Matrix J I ℤ}

include h

lemma maps_approximateAction_of_scaled (hX : X.ScaledTame d S N) (hY : Y.ScaledTame d S N)
    (ha : X.ScaledArrow d S Y (matrixGerm B.U M)) :
    MapsByApproximateAction (fun i ↦ (M i).map (Int.castRingHom (R L _))) (F.x X) (F.x Y) := by
  let b := screen K r
  let s (i : ι) := radius (r-N) (K.height i)
  let f := fun i ↦ approximateAction ((M i).map (Int.castRingHom (R L (b i))))
  let g := fun i x ↦ ComplexDigits.iAct (b i) (M i)ᵀ x
  have he : LimitState.Map (fun i x ↦ f i x - g i x) (F.x Y) (Register.step B b I s) := by
    rw [Register.step_eq_back h.mantle]
    apply (map_to_back (h.mantle.quasi_cut ..)).mpr
    have qg : B.QuasiAdditive g := .of_additive fun _ _ _ ↦ map_add ..
    refine ⟨(map_anchor ((h.width.quasi_approximateAction _).sub qg) _).mono_left (F.bandDial hY).lower, ?_⟩
    apply map_thin
    apply thin_cut_error L h.mantle b s _ M
    · exact sub_of_arrowDial ha (fun j ↦ (hY.wt_le j).trans (by have := h.big; omega))
    · exact fun _ ↦ (radius_mono (Nat.sub_le r N) _).trans (Nat.le_add_right ..)
  exact ((he.anti_right (h.le_shift F hX)).add (F.arrowDial hX hY ha)).congr
    (fun _ _ ↦ sub_add_cancel ..)

lemma matrixImage_of_scaled (hX : X.ScaledTame d S N) (hY : Y.ScaledTame d S N)
    (ha : X.Surj K S Y (matrixGerm B.U M)) :
    matrixImage (fun i ↦ (M i).map (Int.castRingHom (R L _))) 0 (F.x X) = F.x Y :=
  (back_near (h.width.quasi_approximateAction _) (near_integral L h.mantle _ _ ha.bound) ..).trans
    (F.backDial hX hY ha)

lemma matrixPreimage_of_scaled (hX : X.ScaledTame d S N) (hY : Y.ScaledTame d S N)
    (ha : X.Inj K S Y (matrixGerm B.U M)) :
    matrixPreimage (fun i ↦ (M i).map (Int.castRingHom (R L _))) 1 (F.x Y) = F.x X :=
  (forward_near (h.width.quasi_approximateAction _) (near_integral L h.mantle _ _ ha.bound) ..).trans
    (F.forwardDial hX hY ha)

lemma maps_approximateAction (hX : X.Tame K S N) (hY : Y.Tame K S N)
    (ha : X.Arrow K S Y (matrixGerm B.U M)) :
    MapsByApproximateAction (fun i ↦ (M i).map (Int.castRingHom (R L _))) (F.x X) (F.x Y) :=
  h.maps_approximateAction_of_scaled L F (hX.dial K.dial) (hY.dial _) (ha.dial _)

lemma measured_matrixImage (hX : X.Tame K S N) (hY : Y.Tame K S N)
    (ha : X.Surj K S Y (matrixGerm B.U M)) :
    matrixImage (fun i ↦ (M i).map (Int.castRingHom (R L _))) 0 (F.x X) = F.x Y :=
  h.matrixImage_of_scaled L F (hX.dial K.dial) (hY.dial _) ha

lemma measured_matrixPreimage (hX : X.Tame K S N) (hY : Y.Tame K S N)
    (ha : X.Inj K S Y (matrixGerm B.U M)) :
    matrixPreimage (fun i ↦ (M i).map (Int.castRingHom (R L _))) 1 (F.x Y) = F.x X :=
  h.matrixPreimage_of_scaled L F (hX.dial K.dial) (hY.dial _) ha

end Fits
end OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels
