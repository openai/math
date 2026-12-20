module
public import OAI.NumberTheory.RankCircuits.XL.Classic.Stages
public import OAI.NumberTheory.RankCircuits.XL.Classic.Song
public import Mathlib.NumberTheory.LSeries.AbstractFuncEq
public import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Slash

/-! The completed L-function of strongly modular Euler data. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic

namespace Cadence
open CongruenceSubgroup UpperHalfPlane MeasureTheory Filter
open scoped Real Asymptotics
open OAI.NumberTheory.Transcendence.MixedTate.Modular

def ray (d x : ℝ) : ℍ := ofComplex (Complex.I * (x/d : ℝ))

variable {d x : ℝ}

theorem ray_val (hd : 0 < d) (hx : 0 < x) :
    (ray d x : ℂ) = Complex.I * (x/d : ℝ) := by
  have hi : 0 < (Complex.I * (x/d : ℝ)).im := by
    simpa only [Complex.I_mul_im, Complex.ofReal_re] using div_pos hx hd
  rw [ray, ofComplex_apply_of_im_pos hi]

theorem ray_im (hd : 0 < d) (hx : 0 < x) : (ray d x).im = x/d := by
  change ((ray d x : ℂ)).im = _
  rw [ray_val hd hx, Complex.I_mul_im, Complex.ofReal_re]

theorem ray_cont (hd : 0 < d) : ContinuousOn (ray d) (Set.Ioi 0) := by
  rw [isEmbedding_coe.continuousOn_iff]
  have hc : Continuous (fun x : ℝ => Complex.I * (x/d : ℝ)) := by fun_prop
  exact hc.continuousOn.congr fun _ hx => ray_val hd hx

theorem ray_top (hd : 0 < d) : Tendsto (ray d) atTop atImInfty := by
  rw [atImInfty, tendsto_comap_iff]
  exact (tendsto_id.atTop_div_const hd).congr'
    ((eventually_gt_atTop (0:ℝ)).mono fun x hx => (ray_im hd hx).symm)

variable {N : ℕ} [NeZero N] {f : CuspForm (Gamma0 N) 2}

theorem rapid (hd : 0 < d) (f : CuspForm (Gamma0 N) 2) (r : ℝ) :
    (fun x => f (ray d x) - 0) =O[atTop] (· ^ r) := by
  obtain ⟨c, hc, ho⟩ := CuspFormClass.exp_decay_atImInfty' f
  simp only [sub_zero]
  apply (ho.comp_tendsto (ray_top hd)).trans
  apply Asymptotics.IsBigO.trans _ (isLittleO_exp_neg_mul_rpow_atTop (div_pos hc hd) r).isBigO
  apply EventuallyEq.isBigO
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [Function.comp_apply, ray_im hd hx]
  congr 1
  ring

theorem ray_invert {w : ℂ} (he : fricke N f = -w • (f : ℍ → ℂ)) (x : ℝ) (hx : 0 < x) :
    f (ray (√N) (1/x)) = (w * (x ^ (2:ℝ) : ℝ)) • f (ray (√N) x) := by
  have hn := NeZero.pos N
  have hd : 0 < √N := by positivity
  have hd' : (√N : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hn' : (N : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hs : (√N : ℂ) ^ 2 = N := by exact_mod_cast Real.sq_sqrt (show (0:ℝ) ≤ N by positivity)
  have hz : toReal (W N) • ray (√N) x = ray (√N) (1/x) := by
    apply UpperHalfPlane.ext
    rw [smul_W hn, ray_val hd hx, ray_val hd (one_div_pos.2 hx)]
    push_cast
    field_simp
    rw [hs, Complex.I_sq]
    ring
  have hf := congrFun he (ray (√N) x)
  rw [fricke, ← slash_rat, rat_slash_apply (pos_W hn), hz, det_W hn,
    denom_toReal, val_W hn, Pi.smul_apply, ray_val hd hx] at hf
  norm_num [smul_eq_mul] at hf ⊢
  rw [mul_pow, mul_pow, Complex.I_sq, div_pow, hs] at hf
  field_simp at hf ⊢
  linear_combination -hf

def completed (f : CuspForm (Gamma0 N) 2) : ℂ → ℂ :=
  mellin (fun x => f (ray (√N) x))

theorem fe {w : ℂ} (hw : w ≠ 0) (he : fricke N f = -w • (f : ℍ → ℂ)) :
    Differentiable ℂ (completed f) ∧
      ∀ s, completed f (2 - s) = w * completed f s := by
  have hn := NeZero.pos N
  have hd : 0 < √N := by positivity
  have hi := (f.holo'.continuous.comp_continuousOn (ray_cont hd)).locallyIntegrableOn
    (μ := volume) measurableSet_Ioi
  let P : WeakFEPair ℂ := {
    f := fun x => f (ray (√N) x)
    g := fun x => f (ray (√N) x)
    k := 2
    ε := w
    f₀ := 0
    g₀ := 0
    hf_int := hi
    hg_int := hi
    hk := by norm_num
    hε := hw
    h_feq := ray_invert he
    hf_top := rapid hd f
    hg_top := rapid hd f }
  have hP : IsStrongFEPair P := ⟨rfl, rfl⟩
  refine ⟨?_, fun s => ?_⟩
  · change Differentiable ℂ (mellin P.f)
    rw [← hP.Λ_eq]
    exact hP.differentiable_Λ
  · have h := P.functional_equation s
    rw [hP.Λ_eq, hP.symm_Λ_eq, show (P.k : ℂ) = 2 from Complex.ofReal_ofNat _] at h
    exact h

def scale (N : ℕ) (s : ℂ) := (((2 * π / √N : ℝ) : ℂ))^(-s)

theorem completed_scale (s : ℂ) (f : CuspForm (Gamma0 N) 2) :
    completed f s = scale N s * mellin (fun x => f (ray (2*π) x)) s := by
  have hn := NeZero.pos N
  rw [scale, ← smul_eq_mul, ← mellin_comp_mul_left _ _ (by positivity), completed]
  congr 2
  ext x
  dsimp only [ray]
  rw [show (2*π / √N) * x / (2*π) = x / √N by field_simp]

theorem score_ray {g : ℍ → ℂ} {a} (ha : Score g a) (hx : 0 < x) :
    HasSum (fun n => a n * Real.exp (-(n : ℝ) * x)) (g (ray (2*π) x)) := by
  refine (ha _).congr_fun fun n => ?_
  rw [Function.Periodic.qParam, ray_val (by positivity) hx, ← Complex.exp_nat_mul,
    Complex.ofReal_exp]
  congr 2
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  rw [Complex.I_sq]
  ring

variable {A : Atlas}

theorem equals_L (ha : Score f A.tune) {s : ℂ} (hs : 3/2 < s.re) :
    completed f s = scale N s * Complex.Gamma s * LSeries A.tune s := by
  rw [mul_assoc, completed_scale]
  congr 1
  have hm := hasSum_mellin (a := A.tune) (p := fun n => (n : ℝ)) (s := s)
    ?_ (by linarith) (fun _ hx => score_ray ha hx) ?_
  · apply hm.unique
    refine ((A.tune_summable hs).hasSum.mul_left _).congr_fun fun n => ?_
    rw [LSeries.term_def₀ A.tune_zero, Complex.cpow_neg, div_eq_mul_inv,
      Complex.ofReal_natCast, mul_assoc]
  · rintro (_|n)
    · exact Or.inl A.tune_zero
    · right; positivity
  · refine (A.tune_summable hs).norm.congr fun n => ?_
    rw [LSeries.norm_term_eq]
    split
    · next h => simp [h]
    · rfl

omit [NeZero N] in
theorem scale_eq (s) :
    scale N s = (N : ℂ) ^ (s/2) * (2*(π:ℂ))^(-s) := by
  have hn : (0:ℝ) ≤ N := by positivity
  have hx : 2*π / √N = (N : ℝ) ^ (-(1/2:ℝ)) * (2*π) := by
    rw [Real.rpow_neg hn, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
    exact mul_comm ..
  rw [scale, hx, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity)
    (by positivity), ← Complex.cpow_mul_ofReal_nonneg hn]
  push_cast
  rw [show -(1/2) * -s = s/2 by ring]

private theorem nz (N : ℕ) [NeZero N] : ((2 * π / √N : ℝ) : ℂ) ≠ 0 := by
  have hn := NeZero.pos N
  exact_mod_cast (show (2*π / √N : ℝ) ≠ 0 by positivity)

theorem scale_ne (s) : scale N s ≠ 0 := by
  rw [scale, Complex.cpow_def_of_ne_zero (nz N)]
  exact Complex.exp_ne_zero _

def plain (f : CuspForm (Gamma0 N) 2) (s : ℂ) :=
  completed f s * (scale N s)⁻¹ * (Complex.Gamma s)⁻¹

theorem plain_diff (hd : Differentiable ℂ (completed f)) : Differentiable ℂ (plain f) := by
  have ds : Differentiable ℂ (scale N) :=
    differentiable_id.neg.const_cpow (Or.inl (nz N))
  exact (hd.mul (ds.inv (fun s => scale_ne s))).mul Complex.differentiable_one_div_Gamma

theorem plain_complete {s : ℂ} (hs : 0 < s.re) :
    completed f s = scale N s * Complex.Gamma s * plain f s := by
  have hg := Complex.Gamma_ne_zero_of_re_pos hs
  have hn : scale N s ≠ 0 := scale_ne s
  rw [plain]
  field_simp

theorem plain_eq (ha : Score f A.tune) {s : ℂ} (hs : 3/2 < s.re) :
    plain f s = LSeries A.tune s := by
  have hp : 0 < s.re := by linarith
  apply mul_left_cancel₀ (mul_ne_zero (scale_ne (N := N) s)
    (Complex.Gamma_ne_zero_of_re_pos hp))
  rw [← plain_complete hp, equals_L ha hs]

end Cadence
end OAI.NumberTheory.RankCircuits.XL.Classic
