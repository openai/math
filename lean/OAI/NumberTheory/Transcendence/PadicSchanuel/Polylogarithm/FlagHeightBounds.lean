module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.DiskTransport
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm
import OAI.NumberTheory.Transcendence.Shared.MatOp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.Schwarz

/-!
# Height bounds for polylogarithmic flags

For fixed input exponent, choose an output exponent that bounds the
polynomial operations in the flags. The estimates apply to continued moments
with a polynomial bound, including those in small tubes about the endpoint
markings. They also bound the variation of the flags in those tubes.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.Shape

open Filter Metric Matrix
open Real (exp)
open scoped Matrix.Norms.Operator

variable (s : Shape)

public structure Budget (c : s.Code) (H J K : ℝ) (E : ℕ) : Prop where
  high : 128 ≤ H
  k_one : 1 ≤ K
  hj : H ≤ J
  enough : J ≤ H ^ E
  fast : H^E * exp (-H/4) ≤ 1/128
  r : (s.R : ℝ) ≤ J
  two : (2:ℝ)^s.R ≤ J
  fact : 3 * (s.R.factorial : ℝ) ≤ J
  cap : s.CodeBounds c J
  fee : ∀ a ∈ s.support c, a.degree * (K*H) ≤ J/128
  crossMatrix_cost : ∀ {δ : ℝ}, 0 ≤ δ → ∀ {h : s.Lifts ℂ},
    (∀ o i m, ‖(h o i).coeff m‖ ≤ δ) → ‖s.crossMatrix h‖ ≤ J * δ
  total : ∀ {x : s.Q → ℂ}, ‖x‖ ≤ K*H → J^(2*s.R+12) * ‖s.transMat x‖ ≤ H^E
  same : ∀ {x : s.Q → ℂ}, ‖x‖ ≤ K*H → ∀ i j,
    ‖s.transMat x i j‖ ≤ √√(Real.log H) * H ^ (s.grade i - s.grade j)

lemma fast_decay (E : ℕ) : ∀ᶠ H : ℝ in atTop, H^E * exp (-H/4) ≤ 1/128 := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero E (1/4) (by norm_num)
  filter_upwards [h.eventually (ge_mem_nhds (show (0 : ℝ) < 1/128 by norm_num))] with H h
  rwa [neg_div, ← one_div_mul_eq_div, ← neg_mul, ← Real.rpow_natCast]

public lemma budgets (C : ℕ) :
    ∃ E : ℕ, ∀ K : ℝ, 1 ≤ K →
      ∀ᶠ H : ℝ in atTop, ∀ c : s.Code, s.CodeBounds c (H^C) → s.Budget c H (H^(C+2)) K E := by
  obtain ⟨A,_,ha⟩ := s.bound_crossMatrix
  obtain ⟨G,hG,hg⟩ := s.grade_bound_transMat
  obtain ⟨F,hf⟩ := s.bound_transMat
  let E := (C+2)*(2*s.R+12+F)
  refine ⟨E, ?_⟩
  intro K hk
  have hk' : 0 < K := zero_lt_one.trans_le hk
  have hsq := (Real.tendsto_sqrt_atTop.comp
    (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)).eventually
      (eventually_ge_atTop (G * K^s.R))
  filter_upwards [eventually_ge_atTop (128 : ℝ), eventually_ge_atTop K,
    fast_decay E, eventually_ge_atTop (s.R : ℝ), eventually_ge_atTop ((2:ℝ)^s.R),
    eventually_ge_atTop (3 * (s.R.factorial : ℝ)),
    eventually_ge_atTop (Fintype.card s.Q * K * 128), eventually_ge_atTop A, hsq] with
      H high hkH fast r two fact fee hA hg' c hc
  have h₂ : 2 ≤ H := by linarith only [high]
  have h₁ : 1 ≤ H := by linarith only [high]
  have hp : 0 < H := zero_lt_one.trans_le h₁
  have hj : H ≤ H^(C+2) := le_self_pow₀ h₁ (by omega)
  refine ⟨high, hk, hj, pow_le_pow_right₀ h₁ (Nat.le_mul_of_pos_right _ (by omega)),
    fast, r.trans hj, two.trans hj, fact.trans hj, hc.mono (pow_le_pow_right₀ h₁ (by omega)),
    ?_, ?_, ?_, ?_⟩
  · intro a h
    rw [le_div_iff₀ (by norm_num)]
    calc
      _ ≤ Fintype.card s.Q * H^C * (K*H) * 128 := by
        gcongr
        exact degree_le_card_mul (hc.letters a h)
      _ = H^C * (Fintype.card s.Q * K * 128) * H := by ring
      _ ≤ H^C * H * H := by gcongr
      _ = H^(C+2) := by ring
  · exact fun {_} hδ {_} hh =>
      (ha hδ hh).trans (mul_le_mul_of_nonneg_right (hA.trans hj) hδ)
  · intro x hx
    unfold E
    rw [pow_mul, pow_add _ (2*s.R+12) F]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply hf _ (h₂.trans hj)
    calc
      _ ≤ _ := hx
      _ ≤ H^2 := by rw [sq]; gcongr
      _ ≤ H^(C+2) := pow_le_pow_right₀ h₁ (by omega)
  · intro x hx i j
    refine (hg (mul_pos hk' hp) hx i j).trans ?_
    rw [mul_pow, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk
      ((Nat.sub_le ..).trans (s.grade_le _))) hG) hg'

namespace Budget

variable {s} {c : s.Code} {H J K : ℝ} {E : ℕ} {a : s.Q →₀ ℕ} {x : s.Q → ℂ}
  (b : s.Budget c H J K E)

include b

public lemma one_H : 1 ≤ H := by linarith only [b.high]
public lemma pos_H : 0 < H := zero_lt_one.trans_le b.one_H
public lemma h_room : H ≤ K*H := le_mul_of_one_le_left b.pos_H.le b.k_one
public lemma big : 128 ≤ J := b.high.trans b.hj
public lemma one_J : 1 ≤ J := b.one_H.trans b.hj
public lemma pos_J : 0 < J := b.pos_H.trans_le b.hj

lemma degree_le (ha : a ∈ s.support c) : (a.degree : ℝ) ≤ J :=
  calc
    _ ≤ a.degree * (K*H) :=
      le_mul_of_one_le_right (by positivity) (b.one_H.trans b.h_room)
    _ ≤ J/128 := b.fee a ha
    _ ≤ J := by linarith only [b.pos_J]

public lemma dot_cost (hx : ‖x‖ ≤ K*H) (ha : a ∈ s.support c) :
    ‖dot a x‖ ≤ J/128 :=
  (norm_dot_le a (fun _ => (norm_le_pi_norm x _).trans hx)).trans (b.fee a ha)

/-! ## Overall costs -/

section

open scoped MvPolynomialNorm

lemma residueCoefficient_cost (ha : a ∈ s.support c) (k o i) :
    ‖s.residueCoefficient (A := ℂ) c a k o i‖ ≤ J^(2+s.R) := by
  have h₁ := b.one_J
  have hl : s.level i - 1 ≤ s.R := (Nat.sub_le ..).trans (s.level_le i)
  have hd : ‖dot a (MvPolynomial.X (R := ℂ))‖ ≤ J := by
    apply le_trans (norm_dot_le a (fun i => (MvPolynomial.norm_X i).le))
    rw [mul_one]
    exact b.degree_le ha
  rw [residueCoefficient, norm_smul, norm_mul, pow_add, sq]
  apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
  · gcongr
    · simpa using b.cap.weights o i a
    · rw [Complex.norm_natCast]
      refine le_trans ?_ b.two
      exact_mod_cast (Nat.choose_le_two_pow _ _).trans
        (Nat.pow_le_pow_right (by decide) hl)
  · exact (norm_pow_le ..).trans ((pow_le_pow_left₀ (norm_nonneg _) hd _).trans
      (pow_le_pow_right₀ h₁ ((Nat.sub_le ..).trans hl)))

lemma crossMatrix_mix {f : s.MomentSequence} (hf : ∀ a ∈ s.support c, ∀ k < s.R, ‖f a k‖ ≤ J^(s.R+6)) :
    ‖s.crossMatrix (s.mix c f)‖ ≤ J^(2*s.R+11) := by
  have hj := b.pos_J
  rw [show 2*s.R+11 = 2*s.R+10+1 from rfl, pow_succ']
  apply b.crossMatrix_cost (by positivity)
  intro o i m
  apply le_trans (MvPolynomial.norm_coeff_le ..)
  simp only [mix_sum, momentLift_sum, Finset.sum_apply, Pi.smul_apply]
  calc
    _ ≤ ∑ _a ∈ s.support c, ∑ _k ∈ Finset.range s.R, J^(s.R+6)*J^(2+s.R) :=
      norm_sum_le_of_le _ fun a ha => norm_sum_le_of_le _ fun k hk =>
        (norm_smul_le ..).trans (mul_le_mul (hf a ha k (Finset.mem_range.mp hk))
          (b.residueCoefficient_cost ha k o i) (norm_nonneg _) (by positivity))
    _ ≤ J * (J * (J^(s.R+6)*J^(2+s.R))) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      gcongr
      · exact b.cap.size
      · exact b.r
    _ = _ := by ring

end

lemma shear_cost {h : s.Lifts ℂ} (hh : ‖s.crossMatrix h‖ ≤ J^(2*s.R+11)) :
    ‖s.shearMat h‖ ≤ J^(2*s.R+12) := by
  rw [shearMat_eq]
  calc
    _ ≤ 1 + J^(2*s.R+11) :=
      (norm_add_le ..).trans (add_le_add opNorm_one_le hh)
    _ ≤ 2 * J^(2*s.R+11) := by
      rw [two_mul (J^_)]
      exact add_le_add (one_le_pow₀ b.one_J) le_rfl
    _ ≤ J * J^(2*s.R+11) :=
      mul_le_mul_of_nonneg_right (by linarith only [b.big]) (pow_nonneg b.pos_J.le _)
    _ = _ := (pow_succ' J (2*s.R+11)).symm

lemma trim_model {h : s.Lifts ℂ} (hx : ‖x‖ ≤ K*H) (hl : s.Low h)
    (hb : ‖(s.model x h).val‖ ≤ H^E) :
    s.GradedBounds H E (s.model x h).val where
  diag := s.model_self x h
  raises := hl.model_raises x
  bot := s.model_bot x h
  bound i j := (entry_le_opNorm ..).trans hb
  same i j he := by rw [s.model_same x h he]; exact b.same hx i j

/-- Budget criterion for the graded and cross-block estimates. -/
public lemma trims {f : s.MomentSequence} (hx : ‖x‖ ≤ K*H)
    (hf : ∀ a ∈ s.support c, ∀ k < s.R, ‖f a k‖ ≤ J^(s.R+6)) :
    s.GradedGLBounds H E (s.flagOfMoments c x f) := by
  have hk := b.crossMatrix_mix hf
  have hl := s.low_mix c f
  constructor
  · rw [flagOfMoments_model]
    apply b.trim_model hx (hl.shift x)
    rw [← flagOfMoments_model, flagOfMoments, Units.val_mul, val_shear, val_trans]
    refine (norm_mul_le ..).trans (le_trans ?_ (b.total hx))
    exact mul_le_mul_of_nonneg_right (b.shear_cost (by simpa using hk)) (norm_nonneg _)
  · rw [inv_flagOfMoments]
    have hx' : ‖-x‖ ≤ K*H := by simpa
    apply b.trim_model hx' hl.neg
    rw [model, neg_neg, Units.val_mul, val_trans, val_shear]
    refine (norm_mul_le ..).trans (le_trans ?_ (b.total hx'))
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (b.shear_cost hk) (norm_nonneg _)

end Budget

/-! ## Tubes in the standard zone -/

public structure Anchorage (c : s.Code) (H : ℝ) (x : s.Q → ℂ) : Prop where
  size : ‖x‖ ≤ H/50
  letters : ∀ a ∈ s.support c, ‖spin (dot a x)‖ ≤ 3/4

variable {s} {c : s.Code} {H J K : ℝ} {E : ℕ} {x : s.Q → ℂ}

public lemma AdmissibleEndpoint.anchorage (h : s.AdmissibleEndpoint c H x) (hp : 0 ≤ H) : s.Anchorage c H x :=
  ⟨(pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => (h.size j).trans (by linarith),
    fun a ha => (h.letters a ha).trans (by norm_num)⟩

local notation "τ" => tatePeriod

public lemma norm_tau_mul (z : ℂ) : ‖τ * z‖ ≤ 8 * ‖z‖ := by
  rw [norm_mul, norm_tau]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) (norm_nonneg _)

public lemma norm_div_tau (z : ℂ) : ‖z / τ‖ ≤ ‖z‖ := by
  rw [norm_div]
  exact div_le_self (norm_nonneg _) one_le_norm_tau

namespace Anchorage

public lemma upper (h : s.Anchorage c H x) : ∀ a ∈ s.support c, ‖spin (dot a x)‖ < 1 :=
  fun a ha => (h.letters a ha).trans_lt (by norm_num)

public lemma lin (h : s.Anchorage c H x) (i) : ‖τ * x i‖ ≤ H/4 := by
  linarith only [norm_tau_mul (x i), norm_le_pi_norm x i, h.size, norm_nonneg x]

lemma spin_lower (h : s.Anchorage c H x) (i) : exp (-H/4) ≤ ‖spin (x i)‖ := by
  rw [spin, Complex.norm_exp, Real.exp_le_exp, neg_div]
  exact (abs_le.mp ((Complex.abs_re_le_norm _).trans (h.lin i))).1

public lemma spin_upper (h : s.Anchorage c H x) (i) : ‖spin (x i)‖ ≤ exp (H/4) := by
  rw [spin, Complex.norm_exp, Real.exp_le_exp]
  exact (Complex.re_le_norm _).trans (h.lin i)

public lemma fits (h : s.Anchorage c H x) (b : s.Budget c H J K E) : ‖x‖ ≤ K*H :=
  h.size.trans ((div_le_self b.pos_H.le (by norm_num)).trans b.h_room)

end Anchorage

namespace Budget

variable (b : s.Budget c H J K E)

include b

public lemma standardMoments_cost (hx : s.Anchorage c H x) :
    ∀ a ∈ s.support c, ∀ k < s.R, ‖s.standardMoments x a k‖ ≤ J^(s.R+1) := by
  intro a ha k hk
  have hd := b.dot_cost (hx.fits b) ha
  have hi : 1 + ‖dot a x‖ ≤ J := by linarith only [hd, b.big]
  have hj := b.one_J
  apply (norm_uncenteredMoment_outer (hx.letters a ha) k).trans
  rw [pow_succ, mul_comm _ (3:ℝ)]
  gcongr
  · exact (pow_le_pow_left₀ (by positivity) hi k).trans (pow_le_pow_right₀ hj hk.le)
  · apply le_trans _ b.fact
    gcongr

public lemma trims_flag (hx : s.Anchorage c H x) :
    s.GradedGLBounds H E (s.flag c x) := by
  rw [flag_flagOfMoments]
  exact b.trims (hx.fits b) (fun a ha k hk => (b.standardMoments_cost hx a ha k hk).trans
    (pow_le_pow_right₀ b.one_J (by omega)))

lemma fast' : J * exp (-H/4) ≤ 1/128 :=
  (mul_le_mul_of_nonneg_right b.enough (by positivity)).trans b.fast

lemma tiny : exp (-H/4) ≤ 1/128 :=
  (le_mul_of_one_le_left (by positivity) b.one_J).trans b.fast'

variable {i : s.Q} {z : ℂ}

lemma radius (hx : s.AdmissibleEndpoint c H x) (i) : exp (-H/2) < ‖spin (x i)‖ :=
  lt_of_lt_of_le (Real.exp_lt_exp.mpr (by linarith only [b.pos_H]))
    ((hx.anchorage b.pos_H.le).spin_lower i)

lemma log_est (hx : s.AdmissibleEndpoint c H x) (hz : dist z (spin (x i)) ≤ exp (-H/2)) :
    ‖Complex.log (z / spin (x i))‖ ≤ 2 * exp (-H/4) := by
  let q := (z - spin (x i)) / spin (x i)
  have hq : ‖q‖ ≤ exp (-H/4) := by
    unfold q
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (spin_ne _)), ← dist_eq_norm]
    apply hz.trans
    rw [show -H/2 = -H/4 + -H/4 by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_left ((hx.anchorage b.pos_H.le).spin_lower i) (by positivity)
  rw [show z / spin (x i) = 1 + q by simp [q, sub_div]]
  apply (Complex.norm_log_one_add_half_le_self
    (hq.trans (b.tiny.trans (by norm_num)))).trans
  exact mul_le_mul (by norm_num) hq (norm_nonneg _) (by norm_num)

lemma tube (hx : s.AdmissibleEndpoint c H x) (hz : dist z (spin (x i)) ≤ exp (-H/2)) :
    s.Anchorage c H (coordinateLog i x z) := by
  have hl := b.log_est hx hz
  have hp := b.pos_H
  constructor
  · have hx' : ‖x‖ ≤ H/100 := (pi_norm_le_iff_of_nonneg (by positivity)).mpr hx.size
    rw [coordinateLog]
    apply (norm_add_le ..).trans
    rw [Pi.norm_single]
    apply (add_le_add hx' ((norm_div_tau _).trans hl)).trans
    linarith only [b.high, b.tiny]
  intro a ha
  have h : ‖a i * Complex.log (z / spin (x i))‖ ≤ 1/64 := by
    rw [norm_mul, Complex.norm_natCast]
    apply (mul_le_mul (b.cap.letters _ ha i) hl (norm_nonneg _) b.pos_J.le).trans
    linarith only [b.fast']
  rw [coordinateLog, dot_add, dot_single, spin_add, norm_mul]
  apply le_trans (b := 1/2 * (3/2)) _ (by norm_num)
  apply mul_le_mul (hx.letters a ha) _ (norm_nonneg _) (by norm_num)
  rw [spin, mul_left_comm, mul_div_cancel₀ _ tatePeriod_ne_zero, Complex.norm_exp]
  apply (Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans h)).trans
  exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans
    (by norm_num)

lemma tube_ana (hx : s.AdmissibleEndpoint c H x) (hz : dist z (spin (x i)) ≤ exp (-H/2)) :
    AnalyticAt ℂ (fun w => (s.flag c (coordinateLog i x w)).val) z := by
  have hn := coordinateLog_ana (hz.trans_lt (b.radius hx i))
  simp only [flag_flagOfMoments]
  apply s.flagOfMoments_analytic c hn
  intro a ha k _
  exact (uncenteredMoment_ana ((b.tube hx hz).upper a ha) k).comp_of_eq (dot_ana _ hn) rfl

lemma short (hz : dist z (spin (x i)) ≤ exp (-2*H)) :
    dist z (spin (x i)) < exp (-H/2) :=
  hz.trans_lt (Real.exp_lt_exp.mpr (by linarith only [b.pos_H]))

public lemma center (hx : s.AdmissibleEndpoint c H x) (hz : dist z (spin (x i)) ≤ exp (-2*H)) :
    s.Anchorage c H (coordinateLog i x z) ∧ spin (coordinateLog i x z i) = z :=
  ⟨b.tube hx (b.short hz).le, spin_coordinateLog i x (by
    rintro rfl
    exact ((b.short hz).trans (b.radius hx i)).ne (dist_zero_left _))⟩

lemma close (hx : s.AdmissibleEndpoint c H x) (hz : dist z (spin (x i)) ≤ exp (-2*H)) :
    s.Close H (s.flag c (coordinateLog i x z)) (s.flag c x) := by
  intro j k
  let f (w : ℂ) := (s.flag c (coordinateLog i x w)).val j k
  let S := ball (spin (x i)) (exp (-H/2))
  have hd : DifferentiableOn ℂ f S := fun _ hw =>
    (analyticAt_op_iff.mp (b.tube_ana hx (mem_ball.mp hw).le)
      j k).differentiableAt.differentiableWithinAt
  have hb (w) (hw : w ∈ S) : ‖f w‖ ≤ H^E :=
    (b.trims_flag (b.tube hx (mem_ball.mp hw).le)).val.bound j k
  have hm : Set.MapsTo f S (closedBall (f (spin (x i))) (2*H^E)) := by
    rw [two_mul]
    exact fun w hw => (dist_le_norm_add_norm ..).trans
      (add_le_add (hb w hw) (hb _ (mem_ball_self (Real.exp_pos _))))
  have hp := b.pos_H
  calc
    _ = dist (f z) (f (spin (x i))) := by simp [f]
    _ ≤ 2*H^E / exp (-H/2) * exp (-2*H) :=
      (Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hm (b.short hz)).trans
        (mul_le_mul_of_nonneg_left hz (by positivity))
    _ = (2*H^E * exp (-H/4)) * exp (-H-H/4) := by
      rw [div_mul_eq_mul_div, mul_div_assoc, ← Real.exp_sub, mul_assoc (2*H^E),
        ← Real.exp_add]
      ring_nf
    _ ≤ exp (-H-H/4) :=
      mul_le_of_le_one_left (Real.exp_pos _).le (by linarith only [b.fast])
    _ ≤ exp (-H) := Real.exp_le_exp.mpr (by linarith)

public lemma pier (hx : s.AdmissibleEndpoint c H x) (i : s.Q) :
    s.EndpointTube c i H E x := by
  have hs : exp (-H) ≤ exp (-H/2) := Real.exp_le_exp.mpr (by linarith only [b.pos_H])
  exact ⟨hs.trans_lt (b.radius hx i),
    fun _ hz => (b.tube hx (hz.trans hs)).upper,
    fun _ hz => ⟨b.trims_flag (b.center hx hz).1, b.close hx hz⟩⟩

end Budget

end OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.Shape
