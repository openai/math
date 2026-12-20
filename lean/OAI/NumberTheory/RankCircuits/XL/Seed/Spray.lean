module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Shunt
public import OAI.NumberTheory.RankCircuits.XL.Quasi.Moderate

import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import Mathlib.Analysis.MellinInversion

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

/-! Fourier series and Mellin inversion. -/
open UpperHalfPlane hiding I
open Complex MeasureTheory Filter Topology Set
open Quasi
open scoped Real Manifold

namespace Echo
variable (E : Echo)


private lemma dir {s : ℂ} (h : 1 < s.re) :
    HasSum (fun n ↦ E.coeff n / (n:ℂ)^s) (E.L s) :=
  (E.lSeries h).congr_fun fun n ↦ by
    rw [LSeries.term_def₀ E.coeff_zero,cpow_neg,div_eq_mul_inv]

private lemma major {s : ℂ} (h : 1 < s.re) :
    Summable (fun n ↦ ‖E.coeff n‖ / (n:ℝ)^s.re) :=
  (E.dir h).summable.norm.congr fun n ↦ by
    rw [norm_div,norm_natCast_cpow_of_re_ne_zero _ (one_pos.trans h).ne']

lemma provide : ∃ f, Shows 1 (PowerSeries.mk E.coeff) f ∧ Moderate f := by
  have h : Summable (fun n ↦ ‖E.coeff n‖ / (n:ℝ)^2) := by
    simpa using E.major (s := 2) (by norm_num)
  obtain ⟨k,b⟩ := pow_unbounded_of_one_lt (∑' n, ‖E.coeff n‖ / (n:ℝ)^2)
    (by norm_num : (1:ℝ) < 2)
  refine Moderate.expansion _ (k+2) (fun n ↦ ?_)
  rw [PowerSeries.coeff_mk]
  rcases n.eq_zero_or_pos with rfl|hn
  · rw [coeff_zero,norm_zero]; positivity
  exact ((div_le_iff₀ (by positivity)).mp ((h.le_tsum n (by intros; positivity)).trans b.le)).trans
    (by rw [pow_add]; gcongr <;> simp)

def spray := E.provide.choose

lemma shows : Shows 1 (PowerSeries.mk E.coeff) E.spray := E.provide.choose_spec.1
lemma moderate : Moderate E.spray := E.provide.choose_spec.2
lemma holo : MDiff E.spray := E.shows.holomorphic one_pos

open Function.Periodic in
lemma spray_sum (z : ℍ) :
    HasSum (fun n ↦ E.coeff n * qParam 1 z ^ n) (E.spray z) :=
  (E.shows z).congr_fun fun _ ↦ by rw [PowerSeries.coeff_mk]

end Echo

def nozzle (y : ℝ) := ofComplex (y * I)

lemma nozzle_val {y : ℝ} (hy : 0 < y) : (nozzle y : ℂ) = y * I := by
  let z : ℍ := ⟨y * I,by simpa using hy⟩
  exact congrArg (fun z : ℍ ↦ (z:ℂ)) (ofComplex_apply z)

lemma nozzle_cont {y : ℝ} (hy : 0 < y) : ContinuousAt nozzle y := by
  have c : Continuous (fun y : ℝ ↦ (y:ℂ) * I) := by fun_prop
  exact (mdifferentiableAt_ofComplex (by simpa using hy)).continuousAt.comp c.continuousAt

variable (E : Echo) {N : ℚ} {s : ℂ}
open Function.Periodic

private def scaleOut (E : Echo) (t : ℝ) := E.spray (nozzle (t/(2*π)))

private lemma scaleOut_mellin (h : 1 < s.re) :
    mellin (scaleOut E) s = Gamma s * E.L s := by
  have pos (n : ℕ) : E.coeff n = 0 ∨ 0 < (n:ℝ) :=
    n.eq_zero_or_pos.imp (by rintro rfl; simp) (by exact_mod_cast id)
  have terms (t) (ht : t ∈ Ioi 0) :
      HasSum (fun n ↦ E.coeff n * Real.exp (-(n:ℝ)*t)) (scaleOut E t) := by
    refine (E.spray_sum _).congr_fun (fun n ↦ ?_)
    change 0 < t at ht
    rw [qParam,nozzle_val (by positivity),← exp_nat_mul,ofReal_exp]
    push_cast
    congr 2
    have : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
    simp
  exact (hasSum_mellin pos (one_pos.trans h) terms (E.major h)).unique
    (((E.dir h).mul_left _).congr_fun fun n ↦ by rw [ofReal_natCast,mul_div_assoc])

private lemma nozzle_mellin (hn : 0 < N) (h : 1 < s.re) :
    mellin (fun t ↦ E.spray (nozzle (t / √(N:ℝ)))) s = completed E 1 N s := by
  have n : 0 < (N:ℝ) := by positivity
  have pos : 0 < 2*π/√(N:ℝ) := by positivity
  have pw : ((2*π/√(N:ℝ) : ℝ):ℂ) ^ (-s) =
      scale N s * wave (-Real.log (2*π)) s := by
    rw [← wave_log pos,Real.log_div (by positivity) (by positivity),
      Real.log_sqrt n.le,scale,← wave_add,wave,wave]
    push_cast; congr 1; ring
  rw [show (fun t ↦ E.spray (nozzle (t / √(N:ℝ)))) =
      (fun t ↦ scaleOut E (2*π/√(N:ℝ)*t)) by
        unfold scaleOut; ext; congr 2; field_simp,
    mellin_comp_mul_left _ _ pos,scaleOut_mellin E h,smul_eq_mul,pw,completed,zpow_one,diskGamma]
  ring

lemma dial_spray (hn : 0 < N) {t} (ht : 0 < t) :
    dial E N t = E.spray (nozzle (t/√(N:ℝ))) := by
  let f (x) := E.spray (nozzle (x/√(N:ℝ)))
  have e (y) : mellin f (rail (3/2) y) = completed E 1 N (rail (3/2) y) :=
    nozzle_mellin _ hn (by rw [rail_re]; norm_num)
  calc
    _ = mellinInv (3/2) (mellin f) t := by
      unfold rail at e
      simp only [dial,mellinInv,e]
    _ = _ := by
      refine mellinInv_mellin_eq _ f ht ?_ ?_ ?_
      · by_contra ng
        have z : mellin f (↑(3/2:ℝ)) = 0 := integral_undef ng
        unfold f at z
        rw [nozzle_mellin _ hn (by norm_num)] at z
        exact completed_ne _ _ _ (by norm_num) z
      · exact (falls E N).congr (ae_of_all _ (fun y ↦ (e y).symm))
      · exact E.holo.continuous.continuousAt.comp
          ((nozzle_cont (by positivity)).comp (continuousAt_id.div_const _))

lemma nozzle_ext {f g : ℍ → ℂ} (d : MDiff f) (d' : MDiff g)
    (e : ∀ y, 0 < y → f (nozzle y) = g (nozzle y)) : f = g := by
  apply sub_eq_zero.mp (eq_zero_of_frequently (d.sub d') (τ := nozzle 1) ?_)
  intro h
  rw [eventually_nhdsWithin_iff] at h
  obtain ⟨y,m,hy⟩ := (((nozzle_cont (y := 1) one_pos).continuousWithinAt
    (s := Ioi 1)).eventually h |>.and self_mem_nhdsWithin).exists
  change 1 < y at hy
  have p := one_pos.trans hy
  refine m (fun h ↦ hy.ne' ?_) (sub_eq_zero.mpr (e y p))
  have hh := congrArg (fun z : ℍ ↦ Complex.im z) (show nozzle y = nozzle 1 from h)
  simpa only [nozzle_val p,nozzle_val one_pos,mul_I_im,ofReal_re] using hh

lemma Shunt.invert {E : Echo} {μ} (hn : 0 < N) (h : Shunt E N μ)
    (y : ℝ) (hy : 0 < y) :
    E.spray (nozzle (1 / (N*y))) = μ * √(N:ℝ) * y * E.bar.spray (nozzle y) := by
  have n : 0 < (N:ℝ) := by positivity
  have p : 0 < (√(N:ℝ)*y)⁻¹ := by positivity
  have d := h _ p
  rw [dial_spray _ hn p,dial_spray _ hn (inv_pos.mpr p),inv_inv,
    mul_div_cancel_left₀ _ (by positivity),
    show (√(N:ℝ)*y)⁻¹ / √(N:ℝ) = 1 / (N*y) by field_simp; rw [Real.sq_sqrt n.le],
    ofReal_inv,ofReal_mul,div_inv_eq_mul,← mul_assoc μ] at d
  exact d

open MatrixGroups CongruenceSubgroup ModularForm

/-- Cf. Quasi.Library make. -/
lemma Echo.send (L : ℕ) [NeZero L]
    (slash : ∀ γ : SL(2,ℤ), γ ∈ Gamma1 L → E.spray ∣[(1:ℤ)] γ = E.spray) :
    ∃ f : ModularForm (Gamma1 L) 1, ⇑f = E.spray ∧ ∀ n, (qExpansion 1 f).coeff n = E.coeff n := by
  have le : Γ(L) ≤ Gamma1 L := by intro; simp only [Gamma_mem,Gamma1_mem]; tauto
  obtain ⟨G,g⟩ := mem_hol.mp (E.moderate.hol_of_slash E.shows (NeZero.pos L)
    (w := 1) (fun γ e ↦ slash γ (le e)))
  let F : ModularForm (Gamma1 L) 1 := {
    toFun := E.spray
    slash_action_eq' := by rintro _ ⟨γ,e,rfl⟩; exact slash γ e
    holo' := E.holo
    bdd_at_cusps' := by
      intro c hc
      rw [E.shows.unique g]
      apply ModularFormClass.bdd_at_cusps
      rwa [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc ⊢ }
  refine ⟨F,rfl,fun n ↦ ?_⟩
  rw [(shows_qExpansion F one_pos (by simp)).series_unique E.shows one_pos,
    PowerSeries.coeff_mk]
