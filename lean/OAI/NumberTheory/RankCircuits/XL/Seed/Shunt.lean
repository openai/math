module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Shine
public import OAI.NumberTheory.RankCircuits.XL.Seed.Might
public import Mathlib.Analysis.MellinTransform

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

/-! Might allows us to shift Mellin inversion contours. -/
open Complex MeasureTheory Filter Topology Set
open scoped ComplexConjugate

variable {E : Echo} {N : ℚ} {μ : ℂ} {A B : ℂ → ℂ}

private lemma join (h : Reflect E 1 N μ A B)
    (reg : ∀ s : ℂ, 1/2 ≤ s.re → Regular A B s) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ F * B = A := by
  have loc (s : ℂ) : ∃ f, DifferentiableAt ℂ f s ∧
      ∀ᶠ z in 𝓝[≠] s, A z = f z * B z := by
    rcases le_total (1/2) s.re with r|l
    · obtain ⟨f,d,e⟩ := reg s r
      exact ⟨_,d.differentiableAt,e.filter_mono nhdsWithin_le_nhds⟩
    obtain ⟨f,d,e⟩ := reg (1-conj s) (by simp; linarith)
    refine ⟨fun z ↦ μ * flip f z,differentiableAt_const _ |>.mul ?_,?_⟩
    · have d' := (d.differentiableAt.comp (conj s)
        ((differentiableAt_const (1:ℂ)).sub differentiableAt_id)).conj_conj
      rw [RCLike.conj_conj] at d'
      exact d'
    · have ct : Continuous (fun z : ℂ ↦ 1 - conj z) := by fun_prop
      filter_upwards [ct.continuousWithinAt.eventually e,h.flip_ne s] with z eq ne
      apply mul_right_cancel₀ ne
      have flipEq : flip A z = flip f z * flip B z := by
        rw [flip,eq,map_mul]; rfl
      rw [h.fe,flipEq]
      ring
  choose f d e using loc
  have eq (s) : A s = f s s * B s := tendsto_nhds_unique
    ((h.da.continuous.continuousWithinAt).tendsto.congr' (e s))
    ((d s).continuousAt.continuousWithinAt.tendsto.mul h.db.continuous.continuousWithinAt)
  refine ⟨fun z ↦ f z z,fun s ↦ (d s).congr_of_eventuallyEq
    (eventuallyEq_nhds_of_eventuallyEq_nhdsNE ?_ rfl),funext fun s ↦ (eq s).symm⟩
  filter_upwards [entire_ne h.db (h.ne 2 (by norm_num)) s,e s] with z ne p
  exact mul_right_cancel₀ ne ((eq z).symm.trans p)

def dial (E : Echo) (N : ℚ) : ℝ → ℂ :=
  mellinInv (3/2) (completed E 1 N)

def Shunt (E : Echo) (N : ℚ) (μ : ℂ) : Prop :=
  ∀ t, 0 < t → dial E N t = μ / t * dial E.bar N t⁻¹

lemma wave_log {t : ℝ} (h : 0 < t) (z : ℂ) : wave (Real.log t) z = (t:ℂ) ^ z := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr h.ne'),wave,ofReal_log h.le,mul_comm]

open scoped Real in
private lemma dial_eq (E : Echo) (N : ℚ) {t} (h : 0 < t) :
    dial E N t = (1 / (2 * π)) •
      ∫ y, wave (-Real.log t) (rail (3/2) y) * completed E 1 N (rail (3/2) y) := by
  rw [dial,mellinInv]
  have e (z) : wave (-Real.log t) z = (t:ℂ) ^ (-z) := by
    rw [← wave_log h,wave,wave,ofReal_neg,mul_neg,neg_mul]
  simp_rw [e]; rfl

private lemma slide_wave {F : ℂ → ℂ} (d : Differentiable ℂ F)
    (ia : Integrable (fun y ↦ F (rail (-(1/2)) y))) (ib : Integrable (fun y ↦ F (rail (3/2) y)))
    {C : ℝ} (bound : ∀ z : ℂ, z.re ∈ Icc (-(1/2)) (3/2) → ‖F z‖ ≤ Real.exp (C*(1+|z.im|)))
    (r : ℝ) :
    (∫ y, wave r (rail (3/2) y) * F (rail (3/2) y)) =
      ∫ y, wave r (rail (-(1/2)) (-y)) * F (rail (-(1/2)) (-y)) := by
  rw [integral_neg_eq_self (fun y ↦ wave r (rail (-(1/2)) y) * F (rail (-(1/2)) y))]
  have dd : Differentiable ℂ (fun z ↦ wave r z * F z) := (diff_wave _).mul d
  have it {a} (i : Integrable (fun y ↦ F (rail a y))) : Integrable (fun y ↦ wave r (rail a y) * F (rail a y)) := by
    refine (i.norm.const_mul (Real.exp (a*r))).mono' ?_ ?_
    · exact (dd.continuous.comp (rail_cont a)).aestronglyMeasurable
    · exact ae_of_all _ (fun y ↦ by rw [norm_mul,norm_wave,rail_re])
  refine slide (by norm_num) dd (it ia) (it ib) (D := 2 * |r| + C) (C := C) (fun z hz ↦ ?_)
  rw [norm_mul,norm_wave]
  have b : z.re * r ≤ 2 * |r| := (le_abs_self _).trans (by
    rw [abs_mul]
    gcongr
    obtain ⟨l,u⟩ := hz
    exact abs_le.mpr ⟨by linarith,by linarith⟩)
  exact (mul_le_mul_of_nonneg_left (bound z hz) (Real.exp_pos _).le).trans
    (by rw [← Real.exp_add,Real.exp_le_exp]; linarith)

lemma Reflect.shunt (h : Reflect E 1 N μ A B)
    (reg : ∀ s : ℂ, 1/2 ≤ s.re → Regular A B s) : Shunt E N μ := by
  obtain ⟨F,d,eq⟩ := join h reg
  obtain ⟨C,b⟩ := glows d h.db (eq.symm ▸ h.upperA) h.upperB h.anchorB
  have right (z) (hz : 1 < z.re) : F z = completed E 1 N z :=
    mul_right_cancel₀ (h.ne z hz) ((congrFun eq z).trans (h.eq z hz))
  have rb (y) := right (rail (3/2) y) (by rw [rail_re]; norm_num)
  have fe (z) : F z = μ * flip F z := by
    simpa [flip] using h.transfer d (differentiable_const (1:ℂ))
      (fun z hz ↦ by rw [mul_one,right z hz]) z
  have left (y) : F (rail (-(1/2)) y) = μ * completed E.bar 1 N (rail (3/2) (-y)) := by
    rw [fe,flip,
      show 1 - conj (rail (-(1/2)) y) = conj (rail (3/2) (-y)) by apply Complex.ext <;> norm_num,
      right _ (by simp; norm_num)]
    simp [completed,scale_conj,diskGamma_conj,Echo.L_bar]
  have ia : Integrable (fun y ↦ F (rail (-(1/2)) y)) := by
    simp_rw [left]
    exact (falls _ _).comp_neg.const_mul _
  have ib : Integrable (fun y ↦ F (rail (3/2) y)) := by
    simp_rw [rb]
    exact falls _ _
  intro t ht
  rw [dial_eq _ _ ht,dial_eq _ _ (inv_pos.mpr ht),mul_smul_comm,← integral_const_mul]
  simp_rw [← rb]
  rw [slide_wave d ia ib b]
  congr 1
  refine integral_congr_ae (ae_of_all _ (fun y ↦ ?_))
  have w : wave (-Real.log t) (rail (-(1/2)) (-y)) =
      (t:ℂ)⁻¹ * wave (-Real.log t⁻¹) (rail (3/2) y) := by
    have e : exp (Real.log t) = (t:ℂ) := by rw [← ofReal_exp,Real.exp_log ht]
    rw [show rail (-(1/2)) (-y) = 1 - rail (3/2) y by apply Complex.ext <;> norm_num,
      wave,wave,Real.log_inv,neg_neg,ofReal_neg,mul_neg,sub_mul,one_mul,neg_sub,
      exp_sub,e,div_eq_inv_mul]
  dsimp only
  rw [left,neg_neg,w]
  ring

lemma Mirror.shunt [Might] (h : Mirror E 1 N μ) {r R} (tiara : Tiara r R)
    {m : ℕ} [NeZero m] {ν : DirichletCharacter ℂ m}
    (nice : E ∈ Echo.organic) (plays : Plays E R ν) : Shunt E N μ := by
  obtain ⟨A,B,j⟩ := h
  exact j.shunt (Might.extend tiara (NeZero.pos _) nice plays j)
