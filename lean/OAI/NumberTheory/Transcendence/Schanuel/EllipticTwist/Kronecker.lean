module

public import OAI.NumberTheory.Transcendence.Schanuel.EllipticTwist.ThetaNorm
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Fay
public import OAI.NumberTheory.Transcendence.PeriodRelations.KugaSato.Siegel

/-! # Kronecker–Lamé matrix -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticTwist

open UpperHalfPlane Filter
open scoped Topology

namespace Model

open MixedTate.Elliptic
open scoped Matrix MatrixGroups

/-- Weight one with unitary twist. -/
def K (τ : ℍ) (p : Row) (z : ℂ) : ℂ := ex (p 0 * z) * kron τ (arg τ p) z

/-- Constant term at zero of K. -/
def res (τ : ℍ) (p : Row) : ℂ := tatePeriod * p 0 + L τ (arg τ p)

def J (τ : ℍ) (p : Row) (z : ℂ) : ℂ := deriv (K τ p) z - res τ p * K τ p z

/-- Klein form. -/
def D (τ : ℍ) (p : Row) : ℂ := ex (p 0 * arg τ p / 2) * theta τ (arg τ p)

def R (τ : ℍ) (p : Row) : ℂ := -(D τ p ^ 3) / D τ (p+p)

def G (τ : ℍ) (p : Row) (z : ℂ) : Block :=
  !![D τ p * K τ p z, R τ p * J τ p z;
     D τ p * K τ (-p) z, R τ p * J τ (-p) z]

variable {τ : ℍ} {p : Row} {z : ℂ}

lemma D_ne (hp : Off p) (τ : ℍ) : D τ p ≠ 0 := mul_ne_zero (ex_ne _) (hp.w τ).nz

lemma K_ana (hp : Off p) (hz : Away τ z) : AnalyticAt ℂ (K τ p) z :=
  (ex_ana_comp (analyticAt_const.mul analyticAt_id)).mul
    (Kron.joint (hp.w τ).ok hz.ok).slice

lemma J_ana (hp : Off p) (hz : Away τ z) : AnalyticAt ℂ (J τ p) z :=
  (K_ana hp hz).deriv.sub (analyticAt_const.mul (K_ana hp hz))

lemma G_ana (hp : Off p) (hz : Away τ z) (a b) :
    AnalyticAt ℂ (fun w => G τ p w a b) z := by
  fin_cases a <;> fin_cases b <;> simp [G]
  · exact analyticAt_const.mul (K_ana hp hz)
  · exact analyticAt_const.mul (J_ana hp hz)
  · exact analyticAt_const.mul (K_ana hp.neg hz)
  · exact analyticAt_const.mul (J_ana hp.neg hz)

lemma coeAna (τ : ℍ) : AnalyticAt ℂ (fun t => (ofComplex t : ℂ)) (τ : ℂ) := by
  refine analyticAt_id.congr ?_
  filter_upwards [nearby_tau τ] with t ht
  obtain ⟨u,rfl⟩ := ht
  simp

lemma argAna (τ : ℍ) (p) : AnalyticAt ℂ (fun t => arg (ofComplex t) p) (τ : ℂ) :=
  (analyticAt_const.mul (coeAna τ)).add analyticAt_const

lemma K_joint (hp : Off p) (hz : Away τ z) :
    Joint (fun t => K (ofComplex t) p) τ z := by
  have a := (argAna τ p).comp_of_eq (analyticAt_fst (p := ((τ : ℂ),z))) rfl
  have b := (coeAna τ).comp_of_eq (analyticAt_fst (p := ((τ : ℂ),z))) rfl
  apply AnalyticAt.mul (ex_ana_comp (analyticAt_const.mul analyticAt_snd))
  unfold kron
  refine AnalyticAt.div (Joint.comp ?_ b (a.add analyticAt_snd)) ((Joint.comp ?_ b a).mul
    (Joint.comp ?_ b analyticAt_snd)) ?_
  all_goals try exact joint_theta _ _
  simp [(hp.w τ).nz, hz.nz]

lemma G_base {x} (hp : Valid p) (hx : Off x) (τ : ℍ) (a b) :
    AnalyticAt ℂ (fun t => coord (ofComplex t) p x G a b) (τ : ℂ) := by
  have d (p) : AnalyticAt ℂ (fun t => D (ofComplex t) p) (τ : ℂ) :=
    (ex_ana_comp ((analyticAt_const.mul (argAna τ p)).div_const)).mul
      (Joint.comp (joint_theta _ _) (coeAna τ) (argAna τ p))
  have r : AnalyticAt ℂ (fun t => R (ofComplex t) p) (τ : ℂ) :=
    ((d _).pow _).neg.div (d _) (D_ne hp _)
  have joint (q) (hq : Off q) :
      Joint (fun t => K (ofComplex t) q) τ (arg (ofComplex τ) x) := by
    simpa using K_joint hq (hx.w τ)
  have k (q) (hq : Off q) := Joint.comp (joint q hq) analyticAt_id (argAna τ x)
  have j (q) (hq : Off q) :
      AnalyticAt ℂ (fun t => J (ofComplex t) q (arg (ofComplex t) x)) (τ : ℂ) :=
    (Joint.comp (joint q hq).deriv analyticAt_id (argAna τ x)).sub
      ((analyticAt_const.add (Joint.comp (g := fun t => (ofComplex t : ℂ))
        (h := fun t => arg (ofComplex t) q) (L_joint (hq.w _).ok) (coeAna τ)
        (argAna τ q))).mul (k q hq))
  fin_cases a <;> fin_cases b
  · exact (d _).mul (k _ hp.off)
  · exact r.mul (j _ hp.off)
  · exact (d _).mul (k _ hp.off.neg)
  · exact r.mul (j _ hp.off.neg)

/-! ## Determinant -/

lemma J_formula (hp : Off p) (hz : Away τ z) :
    J τ p z = ex (p 0 * z) * (Kron.d τ z (arg τ p) - L τ z * kron τ (arg τ p) z) := by
  have a := ((ex_deriv _).comp z ((hasDerivAt_id z).const_mul (p 0 : ℂ))).mul
    (Kron.hasDeriv (hp.w τ).ok hz.ok)
  change HasDerivAt (K τ p) _ z at a
  rw [J, a.deriv, Kron.d_swap (hp.w τ).ok hz.ok]
  simp [K,res]
  ring

def wr (τ : ℍ) (w z : ℂ) : ℂ :=
  kron τ w z * Kron.d τ z (-w) - kron τ (-w) z * Kron.d τ z w

lemma wr_deriv {w} (hw : Away τ w) (hz : Away τ z) :
    HasDerivAt (fun x => kron τ x z * kron τ (-x) z) (-wr τ w z) w := by
  convert! (Kron.hasDeriv_swap hw.ok hz.ok).mul
    ((Kron.hasDeriv_swap hw.neg.ok hz.ok).comp w (hasDerivAt_id' w).neg) using 1
  simp [wr]; ring

open PeriodPair in
lemma wr_formula {w} (hw : Away τ w) (hz : Away τ z) :
    wr τ w z = -theta τ (w+w) / theta τ w ^ 4 := by
  have v := wr_deriv hw hw
  have e : wr τ w z = wr τ w w := by
    have a := wr_deriv hw hz
    apply neg_injective
    apply a.unique
    apply (v.add_const (℘[stdPair τ] z - ℘[stdPair τ] w)).congr_of_eventuallyEq
    filter_upwards [(stdPair τ).isClosed_lattice.isOpen_compl.mem_nhds hw.ok] with x hx
    rw [Kron.prod_neg hx hz.ok, Kron.prod_neg hx hw.ok]
    ring
  rw [e, wr, Kron.d_eq hw.ok hw.neg.ok]
  simp [kron, theta_neg, theta_zero, (deriv_theta_zero τ).deriv]
  field_simp [hw.nz]

lemma wr_K (hp : Off p) (hz : Away τ z) :
    K τ p z * J τ (-p) z - K τ (-p) z * J τ p z = wr τ (arg τ p) z := by
  rw [J_formula hp.neg hz, J_formula hp hz]
  simp [K,arg_neg,wr]
  field_simp
  ring

lemma wr_D (hp : Off p) (hz : Away τ z) :
    wr τ (arg τ p) z = -D τ (p+p) / D τ p ^ 4 := by
  rw [wr_formula (hp.w τ) hz, D,D,arg_add]
  have e : ex ((p+p) 0 * (arg τ p + arg τ p) / 2) = ex (p 0 * arg τ p / 2) ^ 4 := by
    rw [← ex_nat]
    congr 1
    simp
    ring
  rw [e, mul_pow]
  field_simp [(hp.w τ).nz]

lemma G_det (hp : Valid p) (hz : Away τ z) : (G τ p z).det = 1 := by
  calc
    _ = D τ p * R τ p * wr τ (arg τ p) z := by
      rw [← wr_K hp.off hz]
      simp [G,Matrix.det_fin_two]
      ring
    _ = _ := by
      rw [R, wr_D hp.off hz]
      field_simp [D_ne hp.off τ, D_ne hp τ]

/-! ## Twist -/

lemma kron_n (τ : ℍ) (w z : ℂ) (n : ℤ) :
    kron τ (z + n*τ) w = ex (-(n*w)) * kron τ z w := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc, Kron.tau, ih]
    rw [← mul_assoc, ← ex_add]
    ring_nf
  | pred n ih =>
    rw [Int.cast_sub, Int.cast_one]
    apply mul_left_cancel₀ (ex_ne (-w))
    rw [← Kron.tau, sub_mul, one_mul, add_assoc, sub_add_cancel, ih, ← mul_assoc, ← ex_add]
    ring_nf

lemma K_shift (τ : ℍ) (p) (z : ℂ) (n) :
    K τ p (z + lat τ n) = phase n p * K τ p z := by
  have one : Function.Periodic (fun x => kron τ x (arg τ p)) (n 1) := by
    simpa using (show Function.Periodic (fun x => kron τ x (arg τ p)) 1 from
       fun x => Kron.one τ x (arg τ p)).zsmul (n 1)
  have u := one (z + n 0 * τ)
  dsimp at u
  rw [K,K,Kron.symm, show lat τ n = n 0 * (τ : ℂ) + n 1 by simp [lat,arg,inc],
    ← add_assoc, u, kron_n, Kron.symm]
  rw [show phase n p = ex ((p 0 : ℂ) * n 1 - (p 1 : ℂ) * n 0) from rfl]
  simp only [← mul_assoc, ← ex_add,arg]
  ring_nf

lemma K_diff (hp : Off p) (hz : Away τ z) :
    HasDerivAt (K τ p) (deriv (K τ p) z) z :=
  (K_ana hp hz).differentiableAt.hasDerivAt

lemma J_shift (hp : Off p) (hz : Away τ z) (n) :
    J τ p (z + lat τ n) = phase n p * J τ p z := by
  have e := ((K_diff hp (hz.plus n)).comp_add_const z (lat τ n)).unique
    (((K_diff hp hz).const_mul (phase n p)).congr_of_eventuallyEq
      (Eventually.of_forall fun w => K_shift τ p w n))
  rw [J,J,e,K_shift]
  ring

lemma G_shift (hp : Off p) (hz : Away τ z) (n) :
    G τ p (z + lat τ n) = phased n p * G τ p z := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [G,phased,Matrix.mul_apply, Fin.sum_univ_two, K_shift, J_shift hp hz,
      J_shift hp.neg hz] <;> ring

/-! ## Regularization -/

def F (τ : ℍ) (p : Row) (z : ℂ) : ℂ :=
  ex (p 0 * z) * Kron.hat τ (arg τ p) z

lemma F_zero (hp : Off p) (τ : ℍ) : F τ p 0 = 1 := by
  simp [F,Kron.hat_zero (hp.w τ).ok]

lemma F_ne (τ : ℍ) (p) {z : ℂ} (hz : z ≠ 0) : F τ p z = z * K τ p z := by
  rw [F,K,Kron.symm,Kron.hat_div]
  field_simp

lemma F_res (hp : Off p) (τ : ℍ) : HasDerivAt (F τ p) (res τ p) 0 := by
  have a := Kron.reg_zero (hp.w τ).ok
  rw [Kron.reg,dslope_same] at a
  convert! ((ex_deriv _).comp 0 ((hasDerivAt_id _).const_mul (p 0 : ℂ))).mul
    (Kron.hat_ana (hp.w τ).ok).differentiableAt.hasDerivAt using 1
  simp [res,a,Kron.hat_zero (hp.w τ).ok]

lemma F_ana (Y : 1 / 2 ≤ τ.im) (hp : Off p) (hz : ‖z‖ ≤ 1 / 4) :
    AnalyticAt ℂ (F τ p) z := by
  obtain rfl|zn := eq_or_ne z 0
  · exact (ex_ana_comp (analyticAt_const.mul analyticAt_id)).mul
      (Kron.hat_ana (hp.w τ).ok)
  · refine (analyticAt_id.mul (K_ana hp (tinyAway Y hz zn))).congr ?_
    filter_upwards [eventually_ne_nhds zn] with w hw
    exact (F_ne τ p hw).symm

def H (τ : ℍ) (p : Row) (z : ℂ) : ℂ :=
  z * deriv (F τ p) z - F τ p z - z * res τ p * F τ p z

lemma H_ana (Y : 1 / 2 ≤ τ.im) (hp : Off p) (hz : ‖z‖ ≤ 1 / 4) :
    AnalyticAt ℂ (H τ p) z := by
  have f := F_ana Y hp hz
  exact ((analyticAt_id.mul f.deriv).sub f).sub ((analyticAt_id.mul analyticAt_const).mul f)

lemma H_eq (hp : Off p) (hz : Away τ z) : H τ p z = z ^ 2 * J τ p z := by
  have zn : z ≠ 0 := ne_of_off hz.ok
  have a := ((hasDerivAt_id' z).mul (K_diff hp hz)).congr_of_eventuallyEq
    (show F τ p =ᶠ[𝓝 z] _ by
      filter_upwards [eventually_ne_nhds zn] with w hw
      exact F_ne τ p hw)
  rw [H,a.deriv,F_ne τ p zn,J]
  ring

def reg (τ : ℍ) (p : Row) (z : ℂ) : Block :=
  !![D τ p * z * F τ p z, R τ p * H τ p z;
     D τ p * z * F τ (-p) z, R τ p * H τ (-p) z]

lemma reg_ana (Y : 1 / 2 ≤ τ.im) (hp : Off p) (hz : ‖z‖ ≤ 1 / 4) (a b) :
    AnalyticAt ℂ (fun w => reg τ p w a b) z := by
  fin_cases a <;> fin_cases b
  · exact (analyticAt_const.mul analyticAt_id).mul (F_ana Y hp hz)
  · exact analyticAt_const.mul (H_ana Y hp hz)
  · exact (analyticAt_const.mul analyticAt_id).mul (F_ana Y hp.neg hz)
  · exact analyticAt_const.mul (H_ana Y hp.neg hz)

lemma reg_eq (hp : Off p) (hz : Away τ z) :
    z ^ 2 • G τ p z = reg τ p z := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [reg,G,H_eq hp hz,H_eq hp.neg hz,F_ne τ _ (ne_of_off hz.ok)] <;> ring

/-! ## Modularity -/

structure Cov (γ : SL(2, ℤ)) (τ : ℍ) (r : ℂ) : Prop where
  ne : r ≠ 0
  arg_eq (p : Row) : arg (γ • τ) (move γ p) = arg τ p / r
  D_eq (p : Row) : D (γ • τ) (move γ p) = D τ p / r
  K_eq (p : Row) (z : ℂ) : K (γ • τ) (move γ p) (z / r) = r * K τ p z

namespace Cov

variable {γ : SL(2, ℤ)} {r : ℂ} (h : Cov γ τ r)
include h

lemma R_eq (p) : R (γ • τ) (move γ p) = R τ p / r ^ 2 := by
  rw [R,R, ← move_add, h.D_eq,h.D_eq]
  field_simp [h.ne]

lemma F_eq (hp : Off p) (z) : F (γ • τ) (move γ p) (z/r) = F τ p z := by
  obtain rfl|zn := eq_or_ne z 0
  · rw [zero_div,F_zero hp,F_zero (hp.move' γ)]
  rw [F_ne _ _ (div_ne_zero zn h.ne), F_ne τ p zn,h.K_eq]
  field_simp [h.ne]

lemma res_eq (hp : Off p) : res (γ • τ) (move γ p) = r * res τ p := by
  have a := (show HasDerivAt (F (γ • τ) (move γ p)) (res _ _) (0/r)
    from (zero_div r).symm ▸ F_res (hp.move' γ) (γ • τ)).comp 0
      ((hasDerivAt_id' (0 : ℂ)).div_const r)
  have b := a.unique ((F_res hp τ).congr_of_eventuallyEq (Eventually.of_forall (h.F_eq hp)))
  rw [← b]
  field_simp [h.ne]

lemma J_eq {x} (hp : Off p) (hx : Off x) :
    J (γ • τ) (move γ p) (arg τ x / r) = r ^ 2 * J τ p (arg τ x) := by
  have hz := (hx.move' γ).w (γ • τ)
  rw [h.arg_eq] at hz
  have a := ((K_diff (hp.move' γ) hz).comp (h := fun x => x / r)
    (h₂ := K (γ • τ) (move γ p)) (arg τ x)
    ((hasDerivAt_id' (arg τ x)).div_const r)).unique
      (((K_diff hp (hx.w τ)).const_mul r).congr_of_eventuallyEq
        (Eventually.of_forall (h.K_eq p)))
  field_simp [h.ne] at a
  rw [J,J,h.K_eq,h.res_eq hp,a]
  ring

lemma invt {x} (hp : Off p) (hx : Off x) :
    coord (γ • τ) (move γ p) (move γ x) G = coord τ p x G := by
  unfold coord G
  rw [h.arg_eq, h.D_eq,h.R_eq, ← move_neg, h.K_eq,h.K_eq,h.J_eq hp hx,h.J_eq hp.neg hx]
  field_simp [h.ne]

end Cov

open ModularGroup

lemma move_S (p) : move S p = ![-p 1,p 0] := by
  ext i
  fin_cases i <;> simp [move, S_inv, coe_S, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma move_T (p) : move T p = ![p 0,p 1 - p 0] := by
  ext i
  fin_cases i <;> simp [move, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

lemma cov_T (τ : ℍ) : Cov T τ 1 := by
  have a (p) : arg (T • τ) (move T p) = arg τ p := by
    rw [modular_T_smul]
    simp [arg,move_T]; ring
  have b (z) : theta (T • τ : ℍ) z = theta τ z := by
    rw [modular_T_smul]
    simp [theta,ex_sub,ex_add]
  refine ⟨one_ne_zero, fun p => by rw [a, div_one], ?_, ?_⟩
  · intro p
    rw [D,D,a,b]
    simp [move_T]
  · intro p z
    rw [K,K,a,div_one,kron,kron,b,b,b]
    simp [move_T]

open PeriodRelations.KugaSato.Siegel (theta_S)

lemma cov_S (τ : ℍ) : Cov S τ τ := by
  have a (p) : arg (S • τ) (move S p) = arg τ p / τ := by
    rw [modular_S_smul]
    simp [arg,move_S]
    field_simp [τ.ne_zero]; ring
  refine ⟨τ.ne_zero, a, ?_, ?_⟩
  · intro p
    rw [D,D,a,theta_S, ← mul_div_assoc, ← mul_assoc, ← ex_add]
    congr 3
    simp [arg,move_S]; field_simp [τ.ne_zero]; ring
  · intro p z
    rw [K,K,a,kron,kron, ← add_div,theta_S,theta_S,theta_S]
    have e : ex ((move S p 0 : ℂ) * (z / τ)) * ex ((arg τ p + z)^2 / (2*τ)) =
        ex (p 0 * z) * ex (arg τ p ^ 2 / (2 * τ)) * ex (z ^ 2 / (2 * τ)) := by
      simp only [← ex_add]
      congr 1
      simp [arg,move_S]; field_simp [τ.ne_zero]; ring
    rw [← mul_div_assoc, ← mul_div_assoc, ← mul_assoc, e]
    field_simp [τ.ne_zero,ex_ne]

lemma transform (γ : SL(2, ℤ)) :
    ∀ (τ : ℍ) (p x), Off p → Off x →
      coord (γ • τ) (move γ p) (move γ x) G = coord τ p x G := by
  have h : γ ∈ Subgroup.closure {S,T} := by simp [SpecialLinearGroup.SL2Z_generators]
  induction h using Subgroup.closure_induction with
  | mem γ m =>
    intro τ p x hp hx
    rcases m with rfl|rfl
    · exact (cov_S τ).invt hp hx
    · exact (cov_T τ).invt hp hx
  | one =>
    intro τ p x hp hx
    rw [one_smul, move_one, move_one]
  | mul γ δ _ _ i j =>
    intro τ p x hp hx
    rw [mul_smul, move_mul, move_mul, i _ _ _ (hp.move' δ) (hx.move' δ), j _ _ _ hp hx]
  | inv γ _ i =>
    intro τ p x hp hx
    rw [← i _ _ _ (hp.move' γ⁻¹) (hx.move' γ⁻¹), smul_inv_smul,
      ← move_mul, ← move_mul, mul_inv_cancel, move_one, move_one]

/-! ## Bounds -/

lemma norm_D (τ : ℍ) (p) : ‖D τ p‖ = U τ (arg τ p) := by
  rw [D,norm_mul,norm_ex,U,weight]
  congr 2
  simp [arg]
  field_simp [τ.im_ne_zero]

lemma norm_K (τ : ℍ) (p) (z : ℂ) :
    ‖K τ p z‖ = U τ (arg τ p + z) / (U τ (arg τ p) * U τ z) := by
  have e : -(2*Real.pi*((p 0 : ℂ) * z).im) =
      -weight τ (arg τ p + z) - (-weight τ (arg τ p) + -weight τ z) := by
    simp [weight,arg]
    field_simp [τ.im_ne_zero]
    ring
  simp only [K, kron, norm_mul,norm_ex,norm_div,e,Real.exp_sub,Real.exp_add,U]
  ring

section
variable (e : U.Estimate) (Y : 1 / 2 ≤ τ.im) {h : ℝ} (hn : 0 ≤ h)
include e Y hn

lemma K_bound {k} (kn : 0 ≤ k)
    (hp : Guard τ h (arg τ p)) (hz : Guard τ k z) :
    ‖K τ p z‖ ≤ Real.exp (3 * (e.C * τ.im) + h + k) := by
  rw [norm_K]
  calc
    _ ≤ Real.exp (e.C * τ.im) /
        (Real.exp (-h - e.C * τ.im) * Real.exp (-k - e.C * τ.im)) := by
      have := U_pos hp.away
      have := U_pos hz.away
      gcongr
      · exact e.upper _ Y _
      · exact e.lower _ Y _ _ hn hp
      · exact e.lower _ Y _ _ kn hz
    _ = _ := by rw [← Real.exp_add, ← Real.exp_sub]; ring_nf

lemma R_bound (hp : Guard τ h (arg τ (p+p))) :
    ‖R τ p‖ ≤ Real.exp (4 * (e.C * τ.im) + h) := by
  rw [R,norm_div,norm_neg,norm_pow,norm_D,norm_D]
  calc
    _ ≤ Real.exp (e.C * τ.im) ^ 3 / Real.exp (-h - e.C * τ.im) := by
      have := U_nonneg τ (arg τ p)
      gcongr
      · exact e.upper _ Y _
      · exact e.lower _ Y _ _ hn hp
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_sub]; congr 1; push_cast; ring

lemma res_bound (hp : Guard τ h (arg τ p)) :
    ‖res τ p‖ ≤ Real.exp (3 * (e.C * τ.im) + h + 2) := by
  have off := (away_iff ..).mp hp.away
  rw [← (F_res off τ).deriv]
  let M := Real.exp (3 * (e.C * τ.im) + h + 2)
  change _ ≤ M
  rw [show M = (1 / 4 * M) / (1/4) by ring]
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num)
  · refine DifferentiableOn.diffContOnCl_ball ?_ (Set.Subset.refl _)
    intro z hz
    exact (F_ana Y off (by simpa using hz)).differentiableAt.differentiableWithinAt
  · intro z hz
    have a : ‖z‖ = 1 / 4 := by simpa using hz
    have g := sphereGuard Y a
    rw [F_ne τ p (ne_of_off g.away.ok), norm_mul,a]
    gcongr
    exact K_bound e Y hn (by norm_num) hp g

lemma der_bound {k} (kn : 0 ≤ k) (hp : Guard τ h (arg τ p)) (hz : Guard τ k z) :
    ‖deriv (K τ p) z‖ ≤ Real.exp (3 * (e.C * τ.im) + h + (k+1)) /
      Real.exp (-(k+1)) := by
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (Real.exp_pos _)
  · refine DifferentiableOn.diffContOnCl_ball ?_ (Set.Subset.refl _)
    intro w hw
    exact (K_diff ((away_iff ..).mp hp.away) (hz.near hw).away).differentiableAt.differentiableWithinAt
  · intro w hw
    exact K_bound e Y hn (by linarith) hp (hz.near (Metric.mem_sphere.mp hw).le)

lemma J_bound {k} (kn : 0 ≤ k) (hp : Guard τ h (arg τ p)) (hz : Guard τ k z) :
    ‖J τ p z‖ ≤ Real.exp (6 * (e.C * τ.im) + 2*h + 2*k + 3) := by
  let M := 6 * (e.C * τ.im) + 2*h + 2*k + 2
  have v := mul_nonneg e.pos.le τ.im_pos.le
  apply (norm_sub_le ..).trans
  calc
    _ ≤ Real.exp M + Real.exp M := by
      apply add_le_add
      · apply (der_bound e Y hn kn hp hz).trans
        rw [← Real.exp_sub, Real.exp_le_exp]
        unfold M; linarith
      · rw [norm_mul]
        apply (mul_le_mul (res_bound e Y hn hp) (K_bound e Y hn kn hp hz)
          (norm_nonneg _) (Real.exp_pos _).le).trans
        rw [← Real.exp_add, Real.exp_le_exp]
        unfold M; linarith
    _ ≤ Real.exp 1 * Real.exp M := by
      rw [← two_mul]
      gcongr
      linarith [Real.add_one_le_exp 1]
    _ = _ := by rw [← Real.exp_add]; unfold M; ring_nf

def cost (e : U.Estimate) (τ : ℍ) (h : ℝ) := 10 * (e.C * τ.im) + 5*h + 10

open scoped Matrix.Norms.Elementwise

lemma G_bound (hp : Guard τ h (arg τ (p+p))) (hz : Guard τ (h+2) z) :
    ‖G τ p z‖ ≤ Real.exp (cost e τ h) := by
  have v := mul_nonneg e.pos.le τ.im_pos.le
  have d : ‖D τ p‖ ≤ Real.exp (e.C * τ.im) := by rw [norm_D]; exact e.upper _ Y _
  have l (q) (hq : Guard τ (h+1) (arg τ q)) :
      ‖D τ p * K τ q z‖ ≤ Real.exp (cost e τ h) := by
    rw [norm_mul]
    apply (mul_le_mul d (K_bound e Y (by linarith) (by linarith) hq hz)
      (norm_nonneg _) (Real.exp_pos _).le).trans
    rw [← Real.exp_add, Real.exp_le_exp,cost]
    linarith
  have r (q) (hq : Guard τ (h+1) (arg τ q)) :
      ‖R τ p * J τ q z‖ ≤ Real.exp (cost e τ h) := by
    rw [norm_mul]
    apply (mul_le_mul (R_bound e Y hn hp) (J_bound e Y (by linarith) (by linarith) hq hz)
      (norm_nonneg _) (Real.exp_pos _).le).trans
    rw [← Real.exp_add, Real.exp_le_exp,cost]
    linarith
  have n : Guard τ (h+1) (arg τ (-p)) := by rw [arg_neg]; exact hp.half.neg
  apply (Matrix.norm_le_iff (Real.exp_pos _).le).mpr
  intro i j
  fin_cases i <;> fin_cases j
  · exact l _ hp.half
  · exact r _ hp.half
  · exact l _ n
  · exact r _ n

def cst (e : U.Estimate) := 10*e.C + 8300

lemma cost_le : 4096 * Real.exp (cost e τ h) ≤ Real.exp (cst e * (τ.im + h)) := by
  have a : (4096:ℝ) ≤ Real.exp 4096 := by linarith [Real.add_one_le_exp 4096]
  apply (mul_le_mul_of_nonneg_right a (Real.exp_pos _).le).trans
  rw [← Real.exp_add, Real.exp_le_exp,cost,cst]
  linarith [mul_nonneg e.pos.le hn]

lemma bound (hp : Guard τ h (arg τ (p+p))) (hz : Guard τ h z) :
    ‖G τ p z‖ ≤ Real.exp (cst e * (τ.im + h)) := by
  apply (G_bound e Y hn hp (hz.mono (by linarith))).trans
  apply le_trans _ (cost_le e Y hn)
  exact le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num)

lemma peel (hp : Guard τ h (arg τ (p+p))) :
    Nonempty (Peel (G τ p) (Real.exp (cst e * (τ.im + h)))) := by
  have v : Valid p := (away_iff ..).mp hp.away
  refine Factory.Seed.make (f := reg τ p) ?_
    (fun z zn hz => reg_eq v.off (tinyAway Y hz zn)) (cost_le e Y hn)
  refine ⟨(Real.exp_pos _).le, fun _ hz => reg_ana Y v.off hz, ?_, ?_⟩
  · intro z hz zn
    have a := tinyAway Y hz zn
    rw [← reg_eq v.off a, Matrix.det_smul, G_det v a]
    simp; ring
  · intro z hz i j
    have a := sphereGuard Y hz
    apply (Matrix.norm_entry_le_entrywise_sup_norm _).trans
    rw [← reg_eq v.off a.away, norm_smul, norm_pow,hz]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans
      (G_bound e Y hn hp (a.mono (by linarith)))

end

end Model

open Model in
theorem HasTwist.of_estimates : HasTwist := by
  obtain ⟨e⟩ := U.estimate
  exact ⟨{
    G := G
    C := cst e
    pos := by unfold cst; linarith [e.pos]
    det := fun _ _ _ => G_det
    lattice := fun _ _ _ n hp hz => G_shift hp.off hz n
    transform := fun γ τ p x hp hx => transform γ τ p x hp.off hx
    hol := fun _ _ _ hp hz a b => (G_ana hp.off hz a b).differentiableAt
    holBase := fun _ _ hp hx τ a b => (G_base hp hx τ a b).differentiableAt
    bound := fun _ Y _ _ _ hn => bound e Y hn
    peel := fun _ Y _ _ hn hp => (peel e Y hn hp).some
  }⟩
