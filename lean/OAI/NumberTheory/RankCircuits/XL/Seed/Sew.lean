module

public import OAI.NumberTheory.RankCircuits.XL.Classic.Score
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

namespace Sew
open UpperHalfPlane MatrixGroups CongruenceSubgroup ModularForm Classic
open OAI.NumberTheory.Transcendence.MixedTate.Modular OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve

/-! Sewing together weight-two forms, by reading one out of every t coefficients. -/

variable {t L : ℕ} [NeZero t]

open Matrix in
private lemma shift_matrix (dvd : t^2 ∣ L)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 L) (x : ℤ) :
    ∃ δ ∈ Gamma0 L, (δ 0 0 : ZMod t) = γ 0 0 ∧
      Umat (x / t) * qsl γ = qsl δ * Umat ((x * γ 1 1 ^ 2 : ℤ) / t) := by
  obtain ⟨z,hz⟩ := gamma0_dvd (gamma0_le dvd hγ)
  rw [Nat.cast_pow] at hz
  have det := γ.property
  rw [det_fin_two,hz] at det
  let D := γ 1 1
  obtain ⟨δ,hδ,e⟩ := factor_qsl (γ 0 0 + t*z*x)
    (γ 0 1 - x*D*z*(t*γ 0 1+x*D))
    (γ 1 0) (D - z*t*x*D^2)
    (show (Umat (x / t) * qsl γ).det.val = (Umat ((x * D^2 : ℤ) / t)).det.val by
      rw [det_mul_qsl,det_U,det_U])
    (by
      unfold D
      apply_fun (Int.cast (R := ℚ)) at det
      rw [Units.val_mul,val_U,val_qsl,val_U,mul_fin_two,mul_fin_two,hz]
      push_cast at *
      have tn : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
      apply congr_two
      case hb =>
        linear_combination (norm := (field_simp; ring))
          - (x : ℚ) * (γ 1 1 : ℚ) / t * det
      all_goals simp <;> field_simp <;> ring)
  refine ⟨δ,Gamma0_mem.mpr ?_, ?_, hδ⟩ <;> rw [e] <;> simp [Gamma0_mem.mp hγ]

open SlashAction
local notation "e" => ZMod.stdAddChar

private def quilt (f : ZMod t → ℍ → ℂ) : ℍ → ℂ :=
  (t : ℂ)⁻¹ • ∑ j, ∑ x : ZMod t, e (x * -j) • (f j ∣[(2:ℤ)] Umat (x.val / t))

private lemma shift_score (dvd : t^2 ∣ L)
    (f : ZMod t → ℍ → ℂ) (a : ZMod t → ℕ → ℂ) (score : ∀ j, Score (f j) (a j))
    (slash : ∀ δ ∈ Gamma0 L, ∀ j, f j ∣[(2:ℤ)] δ = f (δ 0 0 ^ 2 * j))
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 L) (j x : ZMod t) :
    Score (e (x * -j) • ((f j ∣[(2:ℤ)] Umat (x.val / t)) ∣[(2:ℤ)] γ))
      (fun n ↦ a (γ 0 0 ^ 2 * j) n * e (x * ((γ 1 1 : ZMod t) ^ 2 * (n : ZMod t) - j))) := by
  obtain ⟨δ,hδ,r,h⟩ := shift_matrix dvd hγ x.val
  rw [Int.cast_natCast] at h
  rw [← slash_qsl, ← slash_mul,h,slash_mul,slash_qsl,slash _ hδ,r]
  convert ((score _).shift _).smul _ using 1
  ext n
  rw [Pi.smul_apply,smul_eq_mul,mul_sub,sub_eq_add_neg,← mul_neg,AddChar.map_add_eq_mul]
  rw [show x * ((γ 1 1 : ZMod t) ^ 2 * n) =
    n • ((x.val * γ 1 1 ^ 2 : ℤ) : ZMod t) by simp; ring]
  rw [AddChar.map_nsmul_eq_pow,ZMod.stdAddChar_coe,mul_div_assoc]
  push_cast
  ring

private lemma quilt_score (dvd : t^2 ∣ L)
    (f : ZMod t → ℍ → ℂ) (a : ZMod t → ℕ → ℂ) (score : ∀ j, Score (f j) (a j))
    (slash : ∀ δ ∈ Gamma0 L, ∀ j, f j ∣[(2:ℤ)] δ = f (δ 0 0 ^ 2 * j))
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 L) :
    Score (quilt f ∣[(2:ℤ)] γ) (fun n ↦ a n n) := by
  simp only [quilt,SL_smul_slash,sum_slash]
  convert (Score.sum (fun j ↦ Score.sum (shift_score dvd f a score slash hγ j) _) _).smul _ using 1
  ext n
  simp only [Pi.smul_apply,Finset.sum_apply,← Finset.mul_sum,
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _),sub_eq_zero,
    ZMod.card,apply_ite Nat.cast,Nat.cast_zero,mul_ite,mul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,smul_eq_mul]
  rw [← mul_assoc (_ ^ 2),← mul_pow,
    gamma0_ad (gamma0_le (dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) dvd) hγ),
    one_pow,one_mul,mul_comm _ (t : ℂ),
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (NeZero.ne _))]

private lemma quilt_form (dvd : t^2 ∣ L)
    (f : ZMod t → ℍ → ℂ) (a : ZMod t → ℕ → ℂ) (tune : ∀ j, InTune (f j))
    (score : ∀ j, Score (f j) (a j))
    (slash : ∀ δ ∈ Gamma0 L, ∀ j, f j ∣[(2:ℤ)] δ = f (δ 0 0 ^ 2 * j)) :
    ∃ F : ModularForm (Gamma0 L) 2, ∀ n, (qExpansion 1 F).coeff n = a n n := by
  have qt : InTune (quilt f) :=
    InTune.space.smul_mem _ (InTune.space.sum_mem fun j _ ↦
      InTune.space.sum_mem fun _ _ ↦ ((tune j).slash _).smul _)
  have h := quilt_score dvd f a score slash (Gamma0 L).one_mem
  rw [slash_one] at h
  have inv : InvAt 2 (Gamma0 L) (quilt f) :=
    fun _ hγ ↦ (quilt_score dvd f a score slash hγ).unique_form h
  let q : Tone := ⟨_,qt⟩
  exact ⟨bundle inv qt.holo qt.bdd,congrFun (Tone.unique_notes (f := q) h)⟩

variable {m : ℕ} [NeZero m]

private def bigger (hm : m ∣ L) (f : ModularForm (Gamma1 m) 1) :
    ModularForm (Gamma1 L) 1 :=
  bundle ((fixed f).mono (gamma1_le hm)) f.holo' (bounded f)

lemma sew [NeZero L] (hm : m ∣ L) (dvd : t^2 ∣ L)
    (f : ModularForm (Gamma1 m) 1) (g : ZMod t → ModularForm (Gamma1 t) 1)
    (slash : ∀ δ ∈ Gamma0 L, ∀ j, (⇑f * ⇑(g j)) ∣[(2:ℤ)] δ = ⇑f * ⇑(g (δ 0 0 ^ 2 * j))) :
    ∃ F : ModularForm (Gamma0 L) 2, ∀ n, (qExpansion 1 F).coeff n =
      (qExpansion 1 f * qExpansion 1 (g n)).coeff n := by
  have td : t ∣ L := dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) dvd
  let h (j) : ModularForm (Gamma1 L) 2 :=
    (bigger hm f).mul (bigger td (g j))
  refine quilt_form dvd (fun j ↦ h j)
    (fun j n ↦ (qExpansion 1 f * qExpansion 1 (g j)).coeff n)
    (fun j ↦ ⟨(h j).holo',bounded (h j),L,inferInstance,
      (fixed (h j)).mono (gamma_le_gamma1 _)⟩) ?_ slash
  intro j
  rw [← UpperHalfPlane.qExpansion_mul
    (ModularFormClass.analyticAt_cuspFunction_zero f one_pos (one_period _))
    (ModularFormClass.analyticAt_cuspFunction_zero (g j) one_pos (one_period _))]
  exact hasSum_qExpansion (f := ⇑(h j)) one_pos (by simpa [Period] using period_of_gamma1 (fixed (h j)))
    (h j).holo' (bounded (h j)).infty
