module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels.ApproximateMatrixAction
public import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Measurement
public import OAI.NumberTheory.Transcendence.Schanuel.Register.Step
import OAI.NumberTheory.Transcendence.Schanuel.Register.RoundingBounds
import OAI.NumberTheory.Transcendence.Schanuel.Register.Windows

/-!
# Step bounds for shifted measurements

A constant-weight profile of degree zero has the step measurement at its shifted radius.
The uniform weight bound gives an upper step bound for the full family of profiles.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels

open OAI.NumberTheory.Transcendence.Schanuel
open OAI.Analysis Matrix Filter Topology OAI.NumberTheory.Transcendence.Schanuel.Growth

open MovingFlags WeightCut LimitState
open scoped Alphabet

attribute [local instance] DigitScale.Facts.of_estimates

variable {ι I : Type}

/-- Normalization and sufficient radius. -/
structure Fits (B : ScaledFamily ι) (K : LogScale B.U) (N r : ℕ) : Prop where
  two_le : ∀ i, 2 ≤ K.height i
  weight_eq : ∀ i, B.weight i = (Real.log (K.height i))⁻¹
  big : 2 * N ≤ r

namespace Fits

variable {B : ScaledFamily ι} {K : LogScale B.U} {N r : ℕ}
variable (h : Fits B K N r)
include h

/-- Auxiliary mantle with the same batch and normalization. -/
abbrev mantle : DigitScale ι where
  toScaledFamily := B
  K := K
  two_le := h.two_le
  weight_eq := h.weight_eq
  N i := ⌈K.height i * K.height i⌉₊
  deep c := (K.grows.eventually (eventually_ge_atTop c)).mono fun i hi ↦
    (mul_le_mul_of_nonneg_right hi ((by norm_num : (0:ℝ) ≤ 2).trans (h.two_le i))).trans
      (Nat.le_ceil _)

lemma width : CompatibleRadixScale B.toScale (screen K r) := by
  refine ⟨h.mantle.weight_tendsto, 2 * r / Real.log 2, ?_⟩
  refine (((band_tendsto r).comp K.grows).div_const _).congr fun i ↦ ?_
  dsimp only [Function.comp]
  rw [div_right_comm, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne',
    h.weight_eq i, div_eq_inv_mul]

lemma mass_radius (s : ℕ) (I : Type) [Fintype I] :
    B.mass (fun i ↦ ComplexDigits (radius s (K.height i)) I) =
      algebraMap ℝ _ (Fintype.card I * (2 * (s : ℝ))) := by
  rw [ScaledFamily.mass, Scale.eval_tendsto_iff]
  refine ((((radius_tendsto s).comp K.grows).const_mul 2).const_mul _).congr fun i ↦ ?_
  rw [h.weight_eq i, ComplexDigits.width_eq, Nat.card_eq_fintype_card]
  dsimp only [Function.comp_apply]
  ring

end Fits

/-! ## Binary shift argument -/

section

private lemma portion {n s p d : ℕ} (ds : s + d = p) (dn : p + d ≤ n) (x : Bits n) :
    Bits.place 0 (n-s)
      (Bits.cut 0 d (Bits.cut p (n-p) (((2:ℤ)^d) • x))) +
      Bits.place d (n-s) (Bits.cut p (n-p) x) =
      Bits.cut s (n-s) x := by
  have key : Bits.cut p d (((2:ℤ)^d) • x) = Bits.cut s d x := by
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
    rw [zsmul_eq_mul, ← Int.cast_mul, Bits.cut_intCast dn, Bits.cut_intCast (by omega)]
    subst p
    rw [pow_add, mul_comm ((2:ℤ)^s), Int.mul_ediv_mul_of_pos _ _ (by positivity)]
  have h := Bits.stitch d (Bits.cut s (n-s) x)
  rw [show n-s-d = n-p by omega, Bits.cut_cut _ _ _ (by omega),
    Bits.cut_cut _ _ _ (by omega), add_zero, ds] at h
  rw [Bits.cut_cut _ _ _ (by omega), add_zero, key]
  exact h

/-- If above the marker and also accepting the marker via dyadic
shift, a tray dominates a lower-cut marker. -/
lemma two_images [StateSpace.Facts] (M : DigitScale ι) [Finite I]
    {n : ι → ℕ} {x : Register M.toScaledFamily n I}
    (s d p : ι → ℕ)
    (ds : ∀ i, s i + d i = p i)
    (dn : ∀ i, p i + d i ≤ n i)
    (id_le : Register.step M.toScaledFamily n I p ≤ x)
    (shift_map : LimitState.Map (fun i z ↦ ((2:ℤ) ^ d i) • z)
      x (Register.step M.toScaledFamily n I p)) :
    Register.step M.toScaledFamily n I s ≤ x := by
  have cut := Register.map_step_cut M n I p
  refine Register.step_le.mpr ⟨(Register.band_step ..).lower.trans id_le, ?_⟩
  have left := (map_anchor (M.quasi_place d 0 (n-s) I) 1).comp
    ((map_anchor (M.quasi_cut (n-p) 0 d I) 1).comp (cut.comp shift_map))
  have right := (map_anchor (M.quasi_place (n-p) d (n-s) I) 1).comp (cut.mono_left id_le)
  apply (left.add right).congr
  exact fun i z ↦ funext fun _ ↦ Prod.ext (portion (ds i) (dn i) _) (portion (ds i) (dn i) _)

end

/-! ## Shifted lamp -/

variable [Fintype I] [DecidableEq I]

variable (I) in
def peak (u : Ultrafilter ι) (v : ℕ) : Profile u I :=
  { paired (fun _ ↦ 0) 1 with wt := fun _ ↦ v }

section

variable {u : Ultrafilter ι} {K S : LogScale u} {X : Profile u I} {N v : ℕ}

lemma peak_tame (hv : v ≤ N) : (peak I u v).Tame K S N :=
  ⟨fun _ ↦ hv, fun _ ↦ Nat.zero_le _, fun _ ↦ Nat.zero_le _, LogScale.All.sub_one.toMild,
    LogScale.All.sub_one.toMild, LogScale.All.sub_one, LogScale.All.sub_one, by
      intro i j h
      simp [peak] at h⟩

lemma arrow_peak (h : ∀ i, X.wt i ≤ v) :
    X.Arrow K S (peak I u v) 1 :=
  ⟨LogScale.All.sub_one, by intro i j hij; specialize h j; simp [peak] at hij; omega,
    fun _ _ hij ↦ (Nat.not_lt_zero _ hij).elim, fun _ _ hij ↦ (Nat.not_lt_zero _ hij).elim⟩

private lemma arrow_shift :
    (peak I u 0).ScaledArrow (dial K) S (peak I u v)
      (matrixGerm u (fun i ↦ diagonal (fun _ ↦ 2 ^ radius v (K.height i)))) := by
  refine ⟨?_, fun _ _ hij ↦ (Nat.not_lt_zero _ hij).elim,
    fun _ _ hij ↦ (Nat.not_lt_zero _ hij).elim⟩
  suffices (dial K).turn (fun _ : I ↦ 0) (fun _ : I ↦ v)
      ((matrixGerm u (fun i ↦ diagonal (fun _ ↦ 2 ^ radius v (K.height i)))).map (glow u))
      = 1 by
    exact this.symm ▸ LogScale.All.sub_one
  ext i j
  simp only [WeightScale.turn_apply, Matrix.map_apply, matrixGerm_apply, diagonal_apply, pow_zero,
    mul_one, Matrix.one_apply]
  split
  · have e : glow u (seqGerm u (fun i ↦ 2 ^ radius v (K.height i))) =
        (dial K).base.val ^ v := by
      rw [dial_pow]
      apply Germ.coe_eq.mpr
      exact Eventually.of_forall fun i ↦ by simp
    rw [e, ← mul_pow, Units.inv_mul, one_pow]
  · rw [show seqGerm u (fun _ ↦ (0 : ℤ)) = 0 from rfl, map_zero, mul_zero]

end

namespace Fits

variable [StateSpace.Facts] {B : ScaledFamily ι} {K S : LogScale B.U} {N r : ℕ} {η : ℝ}
variable (h : Fits B K N r) (F : Measurement B K S N r η)
variable {d : WeightScale K} {v : ℕ} {X : Profile B.U I}
include h

variable (I) in
lemma peak_eq (hv : v ≤ N) :
    F.x (peak I B.U v) =
      Register.step B (screen K r) I (fun i ↦ radius (r-v) (K.height i)) := by
  have hvr : v ≤ r := hv.trans (by have := h.big; omega)
  have lamp : F.x (peak I B.U 0) = _ := F.lamp I
  symm
  apply LimitState.eq_of_length_le
  · apply two_images h.mantle _
      (fun i ↦ radius v (K.height i)) (fun i ↦ radius r (K.height i))
    · intro i; rw [← radius_add, Nat.sub_add_cancel hvr]
    · exact fun _ ↦ Nat.add_le_add_left (radius_mono hvr _) _
    · exact lamp ▸ F.le (peak_tame (Nat.zero_le N)) (peak_tame hv)
        (arrow_peak fun _ ↦ Nat.zero_le v)
    · have m := F.arrowDial (I := I) ((peak_tame (Nat.zero_le N)).dial _)
        ((peak_tame hv).dial _) arrow_shift
      rw [lamp] at m
      apply m.congr
      intro i z
      funext j
      simp [ComplexDigits.iAct_apply, diagonal_apply, ite_smul]
  · apply le_of_eq
    rw [F.length (peak_tame hv), Register.length_step h.mantle]
    have m := h.mass_radius (r + v) I
    have e (i) : radius (r+v) (K.height i) =
        screen K r i - radius (r-v) (K.height i) := by
      have ha := radius_add (r-v) v (K.height i)
      rw [Nat.sub_add_cancel hvr] at ha
      rw [radius_add]
      unfold screen band
      omega
    simp_rw [e] at m
    rw [m]
    simp [Profile.degreeSum, peak, paired]
    ring

lemma le_shift_of_wt (hX : X.ScaledTame d S N)
    (hv : v ≤ N) (hw : ∀ i, X.wt i ≤ v) :
    F.x X ≤ Register.step B (screen K r) I (fun i ↦ radius (r-v) (K.height i)) := by
  rw [← h.peak_eq I F hv]
  exact F.leDial hX ((peak_tame hv).dial _) ((arrow_peak hw).dial _)

lemma le_shift (hX : X.ScaledTame d S N) :
    F.x X ≤ Register.step B (screen K r) I (fun i ↦ radius (r-N) (K.height i)) :=
  h.le_shift_of_wt F hX le_rfl hX.wt_le

lemma shifted (hX : X.ScaledTame d S N)
    (hv : v ≤ N) (hw : ∀ i, X.wt i = v)
    (ha : ∀ i, X.act.degree i = 0) (hd : ∀ i, X.dorm.degree i = 0) :
    F.x X = Register.step B (screen K r) I (fun i ↦ radius (r-v) (K.height i)) := by
  apply LimitState.eq_of_length_le (h.le_shift_of_wt F hX hv (fun i ↦ (hw i).le))
  rw [← h.peak_eq I F hv, F.length (peak_tame hv), F.lengthDial hX]
  simp only [Profile.degreeSum, hw, ha, hd, peak, paired, le_refl]

end Fits
end OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels
