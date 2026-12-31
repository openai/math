module

public import OAI.NumberTheory.Langlands.Param.ArchGamma
public import OAI.NumberTheory.Langlands.ArchLines
import OAI.NumberTheory.Langlands.ArchFactors

/-!
# Gamma factors computed by line expansion
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Param

open ArchBlock ArchGamma

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K] (P Q : Param (LocalWeil K))

private theorem archGamma_ind_weight (hr : absDegree K = 1) (m : ℤ) (t : ℂ) :
    ((weightParam (m,t)).ind (LocalWeil.ofComplex K)).archGamma = GP m t := by
  by_cases hm : m = 0
  · subst m
    rw [ind_real hr, archGamma_add, archGamma_real hr, archGamma_real hr,
      GP_pair 0 t 0 1 (by decide)]
    simp
  · erw [ind_plane_of_ne_zero hr _ hm, archGamma_plane hr]
    rcases lt_or_gt_of_ne hm with h | h
    · simp [abs_of_neg h]
    · simp [abs_of_pos h]

theorem archGamma_plane_mul (hr : absDegree K = 1) (k : ℕ+) (t : ℂ) (e f : Fin 2)
    (he : ((e.val : ℤ) - f.val - k.val) % 2 = 1) :
    ((plane k t).param K * Q).archGamma =
      ((real e (t + k.val / 2)).param K * Q).archGamma *
      ((real f (t - k.val / 2)).param K * Q).archGamma := by
  induction Q using arch_induction with
  | zero => simp
  | add _ _ h₁ h₂ =>
    simp only [mul_add, archGamma_add, h₁, h₂]
    rw [mul_mul_mul_comm]
  | block b hd =>
    cases b with
    | real g s =>
      rw [plane_mul_real hr, real_mul_real hr, real_mul_real hr,
        archGamma_plane hr, archGamma_real hr, archGamma_real hr,
        GP_pair _ _ (e+g) (f+g) (by omega), Int.cast_natCast]
      rw [add_right_comm t s, sub_add_eq_add_sub]
    | plane l s =>
      rw [plane_mul_plane hr, archGamma_add, archGamma_plane hr, archGamma_ind_weight hr,
        real_mul_plane hr, real_mul_plane hr, archGamma_plane hr, archGamma_plane hr,
        PNat.add_coe, Nat.cast_add, GP_parallelogram, Int.cast_natCast]
      rw [add_right_comm t s, sub_add_eq_add_sub]
    | complex => simp [degree, hr] at hd

theorem archGamma_mul_lines_left :
    (P * Q).archGamma = (P.archLines.map (fun χ => (χ.toParam * Q).archGamma)).prod := by
  induction P using arch_induction with
  | zero => simp
  | add _ _ h₁ h₂ => simp [add_mul, h₁, h₂]
  | block b hd =>
    rw [archLines_param hd]
    cases b with
    | real e s =>
      have hr : absDegree K = 1 := hd.symm
      simp only [lines]
      change _ = (({_} : Multiset _).map _).prod
      rw [Multiset.map_singleton, Multiset.prod_singleton, LocalChar.toParam_real hr]
    | complex m s =>
      have hc : absDegree K = 2 := hd.symm
      simp [lines, LocalChar.toParam_complex hc]
    | plane k t =>
      have hr : absDegree K = 1 := hd.symm
      let e : Fin 2 := ⟨(k.val + 1) % 2, Nat.mod_lt _ (by decide)⟩
      have he : (e.val : ℤ) = ((k.val : ℤ) + 1) % 2 := by simp [e]
      have hχ (s : ℂ) : LocalChar.arch K (k.val + 1) s = LocalChar.arch K e.val s := by
        rw [LocalChar.arch_ext_iff, LocalChar.weight_arch_fin]
        simp [LocalChar.weight_arch, hr, he]
      rw [lines, hχ, ← LocalChar.arch_zero]
      change _ = ((_ ::ₘ {_}).map _).prod
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_singleton, Multiset.prod_singleton,
        LocalChar.toParam_real hr, show (0 : ℤ) = (0 : Fin 2).val from rfl,
        LocalChar.toParam_real hr]
      exact archGamma_plane_mul Q hr k t e 0 (by omega)

theorem archGamma_lines :
    P.archGamma = (P.archLines.map (fun χ => χ.toParam.archGamma)).prod := by
  simpa using archGamma_mul_lines_left P 1

set_option backward.isDefEq.respectTransparency.types false in
theorem archGamma_mul_lines :
    (P * Q).archGamma =
      (P.archLines.map (fun χ => (Q.archLines.map (fun η =>
        (χ * η).toParam.archGamma)).prod)).prod := by
  have h (χ : LocalChar K) : (χ.toParam * Q).archGamma =
      (Q.archLines.map (fun η => (χ * η).toParam.archGamma)).prod := by
    rw [mul_comm, archGamma_mul_lines_left]
    simp [mul_comm]
  rw [archGamma_mul_lines_left]
  simp only [h]

end OAI.NumberTheory.Langlands.Param
