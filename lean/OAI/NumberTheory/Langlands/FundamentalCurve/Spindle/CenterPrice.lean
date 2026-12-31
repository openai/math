module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.EnergyTheory.EnergyAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Map

/-!
# Centering by the mean
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open Combinatorics.Langlands


open Entangle
open scoped Matrix.Norms.Elementwise

universe u
variable {L : Type u} [CompleteLattice L] [Ranked L] [CutOK L]
variable {ι : Type} [Fintype ι]
variable (c : Chart L ι) {n : ℕ}

def rent (κ : Fin 2 → ℝ) (e : Form (Test ι)) (G : FlagChain L n) : Form (Test ι) :=
  e - c.g G + cross κ (c.g G)

lemma ax_center [EnergyTheory.{u}] {κ : Fin 2 → ℝ} {e : Form (Test ι)}
    (h : AX c κ e) : AX c.center κ (rent c κ e .one) := by
  let F : FlagChain L 1 := .one
  have g : c.Good F := by
    refine ⟨fun i => ?_, fun A hA => ?_⟩
    · fin_cases i; exact c.reg_bot; exact c.reg_top
    suffices c.w A = c.gW F A by rw [← this]; exact h.finite A hA
    rw [Chart.gW,FlagChain.chainFuel, Fin.sum_univ_one]
    rw [cellFuel,← one_mul (fuel _ _)]
    rw [← ENNReal.ofReal_one]
    refine fuel_map RankIcc.val zero_le_one ?_ c.reg_top rfl ?_ ?_
    · intro y
      exact ⟨fun h => ⟨⟨y, bot_le, le_top⟩,h,rfl⟩, by rintro ⟨x, hx, rfl⟩; exact hx⟩
    · intro x; rw [RankIcc.rk_eq x]; simp [F]
    · intros; simp [F]
  have a := EnergyTheory.centerGrade h g
  let f : RankHom (∀ i, F.Cell i) L := {
    toFun := fun x => (x 0).val
    map_sup' := fun _ _ => rfl
    map_inf' := fun _ _ => rfl
    map_top' := rfl
    map_bot' := rfl
    scale := 1
    scale_nonneg := zero_le_one
    rk_apply' := by intro x; simp [rk_pi,RankIcc.rk_eq,F]
  }
  rw [← one_smul ℝ (rent ..)]
  refine a.transfer f ?_ ?_
  · intro y
    constructor
    · intro hy
      refine ⟨fun i => ⟨y,?_,?_⟩,fun i => hy,rfl⟩
      · fin_cases i; exact bot_le
      · fin_cases i; exact le_top
    · rintro ⟨_,hx,rfl⟩; exact hx 0
  · intro x _
    change c.center.deg (x 0).val = (1:ℝ) • _
    simp [Chart.centerGrade,Chart.pi,Chart.center,Chart.shift,Chart.cell,Chart.slice,F,
      RankIcc.rk_eq,c.deg_bot]

def baseRate : Test ι →ₗ[ℝ] ℝ :=
  (rk (⊤:L))⁻¹ • c.deg ⊤

lemma mass_baseRate (A) : rk (⊤:L) * baseRate c A = c.deg ⊤ A := by
  by_cases h : rk (⊤:L) = 0
  · rw [h,zero_mul, ← eq_of_le_of_rk_ge bot_le (h.le.trans rk_bot.ge),c.deg_bot]; rfl
  exact mul_inv_cancel_left₀ h _

lemma center_val (x A) : c.center.deg x A = c.deg x A - rk x * baseRate c A := by
  simp [Chart.center,Chart.shift,baseRate,sub_eq_add_neg]

variable (F : FlagChain L n)

omit [CutOK L] in
lemma massFee (i A) : F.mass i * c.θ F i A = c.deg (F.hi i) A - c.deg (F.lo i) A := by
  rcases (F.le i).eq_or_lt with e|e
  · simp [Chart.θ,e]
  exact mul_inv_cancel_left₀ (F.mass_pos.mpr e).ne' _

lemma centerFee (i A) : F.mass i * c.center.θ F i A =
    F.mass i * (c.θ F i A - baseRate c A) := by
  rw [massFee, center_val, center_val, mul_sub, massFee, FlagChain.mass]; ring

lemma centerMoment : c.center.g F = c.g F - c.g .one := by
  have sum (A) : ∑ i, F.mass i * c.θ F i A = rk (⊤ : L) * baseRate c A := by
    simp_rw [massFee,mass_baseRate]
    simpa [c.deg_bot] using F.sum_sub (fun x => c.deg x A)
  ext A B
  change c.center.g F A B = (c.g F - c.g .one) A B
  have unit : c.θ .one 0 = baseRate c := by simp [Chart.θ,FlagChain.mass,c.deg_bot,baseRate]
  rw [Form.sub_app, Chart.g_apply, Chart.g_apply, Chart.g_apply, Fin.sum_univ_one, unit]
  have cell i : F.mass i * (c.center.θ F i A * c.center.θ F i B) =
      F.mass i * (c.θ F i A * c.θ F i B) -
      F.mass i * c.θ F i A * baseRate c B -
      F.mass i * c.θ F i B * baseRate c A +
      F.mass i * (baseRate c A * baseRate c B) := by
    by_cases h : F.mass i = 0
    · simp [h]
    rw [mul_left_cancel₀ h (centerFee c F i A), mul_left_cancel₀ h (centerFee c F i B)]
    ring
  simp_rw [cell, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, sum,
    F.sum_mass]
  simp only [FlagChain.mass, FlagChain.lo_one, FlagChain.hi_one,rk_bot]
  ring

lemma centerRent (κ e) : rent c.center κ (rent c κ e .one) F = rent c κ e F := by
  simp only [rent,centerMoment,cross_sub]
  abel

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
