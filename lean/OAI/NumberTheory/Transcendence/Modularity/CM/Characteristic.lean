module

public import OAI.NumberTheory.Transcendence.PadicLogarithms.Gross.QuadraticUnary
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import Mathlib.NumberTheory.ModularForms.SlashActions
public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Unary theta with characteristics

Via Mathlib's inversion law, also differentiated. We only need theta products
at finite-index (not explicit congruence) level: closure under S,T up to
finite multipliers will suffice. This complements the stronger result on
congruence levels in PadicLogarithms.Gross.Quadratic.Unary, here also for linear weights.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.CM

open Filter
open scoped MatrixGroups
open PadicLogarithms.Gross.Quadratic.Theta
open UpperHalfPlane hiding I im re

namespace Θ

open Complex
open scoped Real Topology

def term (d : ℕ) (a b : ℚ) (z : ℂ) (n : ℤ) :=
  (n + (a : ℂ))^d * e ((n + (a : ℂ))^2 / 2 * z + n*b)

def fn (d : ℕ) (a b : ℚ) (z : ℂ) : ℂ :=
  ∑' n, term d a b z n

variable {d : ℕ}

lemma term_e (a b : ℚ) (z : ℂ) (n : ℤ) :
    e ((n + (a : ℂ))^2 / 2 * z + n*b) =
      e ((a : ℂ)^2 / 2 * z) * jacobiTheta₂_term n (a*z+b) z := by
  rw [jacobiTheta₂_term, e_apply, e_apply, ← Complex.exp_add]
  congr 1
  ring

lemma expand0 (a b : ℚ) {z : ℂ} (hz : 0 < z.im) :
    HasSum (term 0 a b z)
      (e ((a : ℂ)^2 / 2 * z) * jacobiTheta₂ (a*z+b) z) := by
  apply ((hasSum_jacobiTheta₂_term _ hz).mul_left _).congr_fun
  intro n
  rw [term, pow_zero, one_mul, term_e]

lemma expand1 (a b : ℚ) {z : ℂ} (hz : 0 < z.im) :
    HasSum (term 1 a b z)
      (e ((a : ℂ)^2 / 2 * z) *
        (a * jacobiTheta₂ (a*z+b) z + jacobiTheta₂' (a*z+b) z / (2 * π * I))) := by
  apply ((((hasSum_jacobiTheta₂_term _ hz).mul_left _).add
    ((hasSum_jacobiTheta₂'_term _ hz).div_const _)).mul_left _).congr_fun
  intro n
  rw [term, pow_one, term_e, jacobiTheta₂'_term]
  field_simp
  ring

lemma hasSum (hd : d ≤ 1) (a b : ℚ) {z : ℂ} (hz : 0 < z.im) :
    HasSum (term d a b z) (fn d a b z) := by
  apply Summable.hasSum
  interval_cases d
  · exact (expand0 a b hz).summable
  · exact (expand1 a b hz).summable

open ModularGroup

def rt (z : ℍ) : ℂ := (-I * z) ^ (1/2 : ℂ)

lemma rt_sq (z : ℍ) : rt z ^ 2 = -I * z := by
  rw [rt, ← cpow_nat_mul]
  norm_num

lemma continuous_rt : Continuous rt := by
  apply (continuous_const.mul continuous_coe).cpow continuous_const
  intro z
  left
  simpa using z.im_pos

lemma fn_S (hd : d ≤ 1) (a b : ℚ) (z : ℍ) :
    fn d a b (S • z : ℍ) =
      rt z * (z : ℂ)^d * e (-(a : ℂ)*b) * fn d b (-a) z := by
  have hz := z.ne_zero
  have hr : rt z ≠ 0 := fun h => by simpa [h,hz] using rt_sq z
  have hz' : ((S • z : ℍ) : ℂ) = -1 / z := by rw [modular_S_smul]; simp [div_eq_mul_inv]
  have eq : (b*(z : ℂ) + -(a:ℂ))/z = a*(-1 / z)+b := by field_simp; ring
  have phase : e ((a : ℂ)^2 / 2 * (-1/z)) =
      e (-(a : ℂ)*b) * e ((b : ℂ)^2 / 2 * z) *
        cexp (-π * I * (b*(z : ℂ) + -(a:ℂ))^2 / z) := by
    rw [← e.map_add_eq_mul, e_apply, e_apply, ← Complex.exp_add]
    congr 1
    field_simp
    ring
  interval_cases d
  · rw [fn, (expand0 _ _ (S • z).im_pos).tsum_eq, fn, (expand0 _ _ z.im_pos).tsum_eq,
      hz', phase, jacobiTheta₂_functional_equation _ z, Rat.cast_neg, eq, ← rt]
    field_simp
  · rw [fn, (expand1 _ _ (S • z).im_pos).tsum_eq, fn, (expand1 _ _ z.im_pos).tsum_eq,
      hz', phase, jacobiTheta₂_functional_equation _ z, jacobiTheta₂'_functional_equation _ z,
      Rat.cast_neg, eq, ← rt]
    field_simp
    ring

lemma fn_T (a b : ℚ) (z : ℍ) :
    fn d a b (T • z : ℍ) =
      e ((a : ℂ)^2 / 2) * fn d a (b+a-1/2) z := by
  rw [modular_T_smul, coe_vadd, Complex.ofReal_one, fn, fn, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [term, term, mul_left_comm (e _), ← e.map_add_eq_mul]
  congr 1
  obtain ⟨m,hm⟩ := Int.two_dvd_mul_add_one n
  apply e_eq_of_int m
  push_cast
  have hn : (n : ℂ) * (n+1) = 2*m := by exact_mod_cast hm
  linear_combination hn/2

lemma fn_shift (a b : ℚ) (j k : ℤ) (z : ℂ) :
    fn d (a+j) (b+k) z = e (-(j : ℂ)*b) * fn d a b z := by
  rw [fn, fn, ← tsum_mul_left, ← (Equiv.addRight j).tsum_eq (fun n => _ * term d a b z n)]
  apply tsum_congr
  intro n
  rw [term, term, Equiv.coe_addRight, mul_left_comm (e _), ← e.map_add_eq_mul]
  push_cast
  rw [add_comm (a:ℂ), ← add_assoc]
  congr 1
  apply e_eq_of_int (n*k)
  push_cast
  ring

lemma generate (P : SL(2,ℤ) → Prop) (s : P S) (t : P T)
    (mul : ∀ {x y}, P x → P y → P (x*y)) (γ) : P γ := by
  have si : P S⁻¹ := by
    have : S⁻¹ = S*S*S := by
      apply Subtype.ext
      simp [ModularGroup.coe_S]
    rw [this]; exact mul (mul s s) s
  have one : P 1 := inv_mul_cancel S ▸ mul si s
  have h : γ ∈ Subgroup.closure {S,T} := by simp [SpecialLinearGroup.SL2Z_generators]
  suffices P γ ∧ P γ⁻¹ from this.1
  induction h using Subgroup.closure_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl
    · exact ⟨s,si⟩
    · have : T⁻¹ = S⁻¹*T*S*T*S := by
        apply Subtype.ext
        simp [ModularGroup.coe_S,ModularGroup.coe_T]
      exact ⟨t, by rw [this]; exact mul (mul (mul (mul si t) s) t) s⟩
  | one => exact ⟨one, by simpa⟩
  | mul _ _ _ _ hx hy => exact ⟨mul hx.1 hy.1, by rw [mul_inv_rev]; exact mul hy.2 hx.2⟩
  | inv _ _ ih => exact ⟨ih.2, by rw [inv_inv]; exact ih.1⟩

lemma cocycle {g h : GL (Fin 2) ℝ} (hh : 0 < h.det.val) (z : ℍ) :
    denom (g*h) z = denom g (h • z : ℍ) * denom h z := by
  rw [denom_cocycle g h z.im_ne_zero, coe_smul_of_det_pos hh]

lemma jmul (g h : SL(2,ℤ)) (z : ℍ) :
    denom (Matrix.SpecialLinearGroup.mapGL ℝ (g*h)) z =
      denom g (h • z : ℍ) * denom h z := by
  rw [map_mul,cocycle (by simp)]
  rfl

variable (N : ℕ)

def r (j : ℤ) : ℚ := j / (2*N)

def eN := 4 * (2*N)^2

lemma phase (w : ℂ) (j : ℤ) (h : (2 * eN N : ℂ) * w = j) :
    e w ^ (2 * eN N) = 1 := by
  rw [← e.map_nsmul_eq_pow, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, h, e_intCast]

lemma rt_pow (z : ℍ) :
    rt z ^ (2 * eN N) = (z : ℂ) ^ eN N := by
  rw [pow_mul,rt_sq, mul_pow, eN,pow_mul, (show (-I)^4 = 1 by rw [show (-I)^4 = I^4 by ring, I_pow_four]),
    one_pow, one_mul]

variable [NeZero N]

set_option backward.isDefEq.respectTransparency false in
lemma transform (hd : d ≤ 1) (γ : SL(2,ℤ)) :
    ∀ j k, ∃ (j' k' : ℤ) (F : ℍ → ℂ), Continuous F ∧
      (∀ z, F z ^ (2 * eN N) = denom γ z ^ ((1+2*d)*eN N)) ∧
      ∀ z, fn d (r N j) (r N k) (γ • z : ℍ) = F z * fn d (r N j') (r N k') z := by
  have : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  induction γ using generate with
  | s =>
    intro j k
    refine ⟨k,-j, fun z => rt z * (z : ℂ)^d * e (-(r N j : ℂ)*r N k),
       (continuous_rt.mul (continuous_coe.pow d)).mul continuous_const,
      ?_, fun z => ?_⟩
    case refine_2 =>
      rw [show r N (-j) = -r N j from by simp [r,neg_div]]
      exact fn_S hd (r N j) (r N k) z
    intro z
    rw [mul_pow, mul_pow, rt_pow, phase N _ (-8*j*k), mul_one,
      ← pow_mul, ← pow_add, denom_S, show eN N + d * (2 * eN N) = (1 + 2 * d) * eN N by ring]
    unfold eN r
    push_cast
    field_simp
    ring
  | t =>
    intro j k
    refine ⟨j,k+j-N,fun _ => e ((r N j : ℂ)^2 / 2), continuous_const, fun z => ?_, fun z => ?_⟩
    · rw [phase N _ (4*j^2)]
      · simp [denom,T]
      · unfold eN r
        push_cast
        field_simp
    · have : r N (k+j-N) = r N k + r N j - 1/2 := by
        have : (N : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne N
        unfold r; push_cast; field_simp
      rw [this]
      exact fn_T ..
  | @mul g h hg hh =>
    intro j k
    obtain ⟨j',k',F,cf,pf,hf⟩ := hg j k
    obtain ⟨j'',k'',G,cg,pg,hg'⟩ := hh j' k'
    have c : Continuous (fun z : ℍ => h • z) :=
      continuous_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ h)
    refine ⟨j'',k'',fun z => F (h • z) * G z, (cf.comp c).mul cg, fun z => ?_, fun z => ?_⟩
    · rw [mul_pow, pf, pg, ← mul_pow, ← jmul]
      rfl
    · rw [mul_smul, hf, hg', mul_assoc]

abbrev Slot := Set.Ico (0 : ℤ) (2*N)

lemma reduce (j) : ∃ (i : Slot N) (k : ℤ), r N j = r N i + k := by
  have hn : (0 : ℤ) < 2*N := mul_pos (by decide) (by exact_mod_cast NeZero.pos N)
  refine ⟨⟨j%(2*N), Int.emod_nonneg _ hn.ne', Int.emod_lt_of_pos _ hn⟩, j / (2*N), ?_⟩
  rw [r,r,div_eq_iff,add_mul,div_mul_cancel₀]
  · rw [mul_comm _ (2 * (N : ℚ))]
    exact_mod_cast (Int.emod_add_mul_ediv j (2*N)).symm
  · exact_mod_cast hn.ne'
  · exact_mod_cast hn.ne'

lemma transform_fin (hd : d ≤ 1) (γ : SL(2,ℤ)) (j k) :
    ∃ (i m : Slot N) (F : ℍ → ℂ), Continuous F ∧
      (∀ z, F z ^ (2 * eN N) = denom γ z ^ ((1+2*d)*eN N)) ∧
      ∀ z, fn d (r N j) (r N k) (γ • z : ℍ) = F z * fn d (r N i) (r N m) z := by
  obtain ⟨j',k',F,c,p,h⟩ := transform N hd γ j k
  obtain ⟨i,t,hi⟩ := reduce N j'
  obtain ⟨m,u,hm⟩ := reduce N k'
  refine ⟨i,m,fun z => F z * e (-(t:ℂ)*r N m), c.mul continuous_const, fun z => ?_, fun z => ?_⟩
  · rw [mul_pow,p, phase N _ (-16*N*t*m), mul_one]
    have : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
    unfold eN r; push_cast; field_simp; ring
  · rw [h, hi, hm, fn_shift, mul_assoc]

/-! ### Cusp limit (as for Unary.tendsto_theta) -/

lemma term_norm (a b : ℚ) (n : ℤ) (z : ℂ) :
    ‖term d a b z n‖ =
      ‖(n+(a:ℂ))^d‖ * Real.exp (-(π * (n + (a:ℝ))^2) * z.im) := by
  rw [term, norm_mul, e_apply, norm_exp]
  congr 2
  simp [sq]
  ring

lemma limit (hd : d ≤ 1) (a b : ℚ) :
    ∃ c : ℂ, Tendsto (fun z : ℍ => fn d a b z) atImInfty (𝓝 c) ∧ (d = 1 → c = 0) := by
  refine ⟨∑' n : ℤ, if n + a = 0 then term d a b I n else 0, ?_, ?_⟩
  · have ht : Tendsto (fun z : ℍ => (z:ℂ).im) atImInfty atTop := tendsto_comap
    apply tendsto_tsum_of_dominated_convergence
      (hasSum hd a b (by simp : 0 < I.im)).summable.norm
    · intro n
      split_ifs with hn
      · have h : n + (a : ℂ) = 0 := by exact_mod_cast hn
        simp [term, h]
      · have h : n + (a : ℝ) ≠ 0 := by exact_mod_cast hn
        rw [tendsto_zero_iff_norm_tendsto_zero]
        simp_rw [term_norm]
        simpa only [Function.comp_apply, mul_zero] using
          (Real.tendsto_exp_atBot.comp
            (ht.const_mul_atTop_of_neg (neg_neg_of_pos (mul_pos Real.pi_pos (sq_pos_of_ne_zero h))))).const_mul
            ‖(n+(a:ℂ))^d‖
    · filter_upwards [ht.eventually (eventually_ge_atTop I.im)] with z hz n
      rw [term_norm,term_norm]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left hz (neg_nonpos.mpr (by positivity)))) (norm_nonneg _)
  · rintro rfl
    have h (n : ℤ) (hn : n + a = 0) : term 1 a b I n = 0 := by
      have : n + (a : ℂ) = 0 := by exact_mod_cast hn
      simp [term,this]
    simp +contextual [h]

end Θ
end OAI.NumberTheory.Transcendence.Modularity.CM
