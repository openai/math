module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.BinaryMatrices
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ColumnTrimming
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.CoordinateGenerators

/-!
# Changes of labels and coordinates on theta blocks

We work directly on label lifts. First get a group-valued multiplier
for each modular element (on `raw`, the multipliers don't depend on
the labels). Then account for changing the half-lift and changing the
label by an integer vector. Everything assembled here at block level,
in preparation for applying to grids and dressing up the formulas
with the Fourier bases.
-/

@[expose] public section
noncomputable section

open Set
open scoped Matrix MatrixGroups UpperHalfPlane

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

open ModularGroup (S T)
open ModularForm (eta)
open Complex (I)
open PadicLogarithms.Torus

variable (γ : SL(2,ℤ))

lemma move (v) :
    LPerm ℝ γ v false = γ.val 0 0 * v false - γ.val 0 1 * v true ∧
    LPerm ℝ γ v true = γ.val 1 1 * v true - γ.val 1 0 * v false := by
  simp [LPerm_apply,Matrix.mulVec,dotProduct,LZ,motion_apply,reverseSign_apply]
  exact ⟨add_comm ..,rfl⟩

lemma bracket_move (v w) :
    bracket (LPerm ℝ γ v) (LPerm ℝ γ w) = bracket v w := by
  have d : (γ.val 0 0:ℝ) * γ.val 1 1 - (γ.val 0 1:ℝ) * γ.val 1 0 = 1 := by
    exact_mod_cast (Matrix.det_fin_two γ.val).symm.trans γ.property
  rw [bracket,(move γ v).1,(move γ v).2,(move γ w).1,(move γ w).2,bracket]
  linear_combination (v false * w true - v true * w false) * d

lemma move_add (v w) : LPerm ℝ γ (v+w) = LPerm ℝ γ v + LPerm ℝ γ w :=
  by rw [← aspect_tilt, IntegralGridChange.tilt_add]

lemma move_smul (x : ℝ) (v) : LPerm ℝ γ (x • v) = x • LPerm ℝ γ v :=
  by rw [← aspect_tilt, IntegralGridChange.tilt_smul]

lemma move_zero {R : Type*} [CommRing R] : LPerm R γ 0 = 0 := by rw [LPerm_apply,Matrix.mulVec_zero]

lemma move_S (v) : LPerm ℝ S v false = v true ∧ LPerm ℝ S v true = -v false := by
  simpa [ModularGroup.S] using move S v

lemma move_T (v) : LPerm ℝ T v false = v false - v true ∧ LPerm ℝ T v true = v true := by
  simpa [ModularGroup.T] using move T v

/-! ## Generators -/

lemma Z_T (τ v) : Z (T • τ) (LPerm ℝ T v) = Z τ v := by
  rw [Z,Z,coe_T,(move_T v).1,(move_T v).2,Complex.ofReal_sub]
  ring

lemma eta_T (τ : ℍ) : eta (T • τ : ℍ) = e (1/24) * eta τ := by
  rw [eta_P,eta_P,coe_T,add_div,e_add,e_add,e_one,mul_one]
  ring

lemma oddNorm_T (τ v) : oddNorm (T • τ) (LPerm ℝ T v) = e (1/12) * oddNorm τ v := by
  rw [oddNorm,Z_T,theta_T,eta_T,(move_T v).2,mul_left_comm,mul_div_mul_comm,
    ← e_sub,oddNorm]
  norm_num

lemma evenNorm_T (τ v j) : evenNorm (T • τ) (LPerm ℝ T v) j =
    e (-(1/24)) * (evenNorm τ v j * (if j then I else 1)) := by
  rw [evenNorm,Z_T,even_T,eta_T,(move_T v).2,e_neg,evenNorm]
  ring

lemma chirp_rule (τ v w) :
    raw (T • τ) (LPerm ℝ T v) (LPerm ℝ T w) =
      e (-5/24) • (raw τ v w * quarterPhase) := by
  ext σ j : 1
  simp only [raw, Matrix.smul_apply, quarterPhase, Matrix.mul_diagonal, Matrix.of_apply]
  rw [← move_smul, ← move_add, bracket_move, oddNorm_T, evenNorm_T]
  rw [smul_eq_mul,mul_pow,mul_left_comm,mul_div_mul_comm, ← e_nat_mul, ← e_sub]
  ring_nf

lemma Z_S (τ : ℍ) (v) : Z (S • τ) (LPerm ℝ S v) = Z τ v / τ := by
  rw [Z,Z,coe_S,(move_S v).1,(move_S v).2,Complex.ofReal_neg]
  field_simp [τ.ne_zero]
  ring

lemma quad_S (τ : ℍ) (v : Plane ℝ) :
    LPerm ℝ S v true * (Z τ v / τ) + Z τ v ^ 2 / τ = v true * Z τ v := by
  rw [(move_S v).2,Complex.ofReal_neg,Z]
  field_simp [τ.ne_zero]
  ring

lemma oddNorm_S (τ v) :
    oddNorm (S • τ) (LPerm ℝ S v) = -I * oddNorm τ v := by
  rw [oddNorm,Z_S,theta_S,eta_S,oddNorm, ← quad_S, add_div,e_add,
    show Z τ v ^ 2 / τ / 2 = Z τ v ^ 2 / (2*τ) by ring]
  field_simp [rt_ne]

lemma evenNorm_S (τ v j) :
    evenNorm (S • τ) (LPerm ℝ S v) j = ∑ i, evenNorm τ v i * binary i j := by
  rw [evenNorm,Z_S,even_S,eta_S,Finset.mul_sum,Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [evenNorm, ← quad_S, e_add,binary,Matrix.of_apply]
  field_simp [rt_ne]

lemma binary_rule (τ v w) :
    raw (S • τ) (LPerm ℝ S v) (LPerm ℝ S w) = -(raw τ v w * binary) := by
  ext σ j : 1
  simp only [Matrix.neg_apply,Matrix.mul_apply,raw,Matrix.of_apply]
  rw [← move_smul, ← move_add, bracket_move, oddNorm_S, evenNorm_S,
    mul_pow,neg_sq,Complex.I_sq, neg_one_mul,div_neg, Finset.mul_sum,Finset.sum_div]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ => by ring)

namespace FinitePhaseMatrix
variable {d : ℕ} {A B : Mat Bool}

/-- The unit is a word. -/
lemma one : FinitePhaseMatrix d 1 := ⟨1,1,one_pow _,.one,(one_smul ..).symm⟩

lemma phase {z : ℂ} (hz : z ^ d = 1) (h : GeneratedThetaAction A) : FinitePhaseMatrix d (z • A) :=
  ⟨_,_,hz,h,rfl⟩

lemma mul (a : FinitePhaseMatrix d A) (b : FinitePhaseMatrix d B) : FinitePhaseMatrix d (A * B) := by
  obtain ⟨z,A,hz,a,rfl⟩ := a
  obtain ⟨w,B,hw,b,rfl⟩ := b
  rw [smul_mul_assoc,mul_smul_comm,smul_smul]
  exact phase (by rw [mul_pow,hz,hw,mul_one]) (.mul a b)

lemma adj (a : FinitePhaseMatrix d A) : FinitePhaseMatrix d Aᴴ := by
  obtain ⟨z,A,hz,a,rfl⟩ := a
  rw [Matrix.conjTranspose_smul]
  exact phase (by rw [← star_pow,hz,star_one]) (.adj a)

end FinitePhaseMatrix

lemma raw_move {d : ℕ} (h : 24 ∣ d) :
    ∃ B, FinitePhaseMatrix d B ∧ ∀ τ v w,
      raw (γ • τ) (LPerm ℝ γ v) (LPerm ℝ γ w) = raw τ v w * B := by
  have h4 : 4 ∣ d := (by decide : 4 ∣ 24).trans h
  induction γ using Modularity.CM.Θ.generate with
  | s =>
    have e : Even d := even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans h4)
    exact ⟨_, .phase e.neg_one_pow .bin,
      fun τ v w => by rw [binary_rule, neg_one_smul, mul_neg]⟩
  | t =>
    have e : e (-5/24) ^ d = 1 := by
      obtain ⟨_,rfl⟩ := h
      rw [pow_mul, ← e_nat_mul, show _ * (-5/24) = ((-5:ℤ):ℂ) by norm_num, e_int, one_pow]
    exact ⟨_, .phase e .quarterPhase,
      fun τ v w => by rw [chirp_rule,mul_smul_comm]⟩
  | mul ig ir =>
    obtain ⟨A,ha,ea⟩ := ig
    obtain ⟨B,hb,eb⟩ := ir
    exact ⟨_, .mul hb ha, fun τ v w =>
      by rw [mul_smul,map_mul,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,ea,eb,mul_assoc]⟩

/-! ## Half-lifts -/

lemma clear_root {d x} (h : Clear d x) : e x ^ d = 1 := by
  rw [← e_nat_mul, mul_comm, clear_e h]

lemma xor_lift {x} (h : Clear 2 x) :
    ∃ p : Bool, ∀ j : Bool, ∃ b : ℤ, j.toNat + 2*x = (p ^^ j).toNat + 2 * (b:ℝ) := by
  obtain ⟨k,hk⟩ := h.mem_bot
  push_cast at hk
  simp_rw [hk]
  rcases Int.even_or_odd k with ⟨k,rfl⟩ | ⟨k,rfl⟩
  · exact ⟨false,fun _ => ⟨k, by simp [two_mul]⟩⟩
  · exact ⟨true,fun j => ⟨k+j.toNat, by cases j <;> simp <;> ring⟩⟩

lemma xor_sign {x} (h : Clear 2 x) :
    ∃ q : Bool, ∀ j : Bool, e (j.toNat * x : ℝ) = sign (q && j) := by
  rcases sq_eq_one_iff.mp (clear_root h) with e|e
  · exact ⟨false,fun j => by cases j <;> simp [sign,e_zero,e]⟩
  · exact ⟨true,fun j => by cases j <;> simp [sign,e_zero,e]⟩

lemma half_turn (w h : Plane ℝ) (hc : ∀ i, Clear 2 (h i)) :
    ∃ P, PauliShift h P ∧ ∀ τ v,
      raw τ v (w+h) = raw τ v w * (e (bracket h w) • P) := by
  obtain ⟨p,hp⟩ := xor_lift (hc true)
  obtain ⟨q,hq⟩ := xor_sign (hc false)
  have z (i) : ∃ a : ℤ, 2 * h i = a := by simpa using (hc i).mem_bot
  refine ⟨_, ⟨tip_mem p q (clear_root ((hc false).mul (hc true))), fun j =>
    ⟨_, hp j, fun i => ?_⟩⟩, fun τ v => ?_⟩
  · rw [tip,Matrix.of_apply,Complex.ofReal_add,e_add,hq,mul_comm]
  ext σ j : 1
  rw [mul_smul_comm, Matrix.smul_apply, smul_eq_mul, mul_tip,
    raw_half τ v w h σ _ j (z _) (z _) (hp j), halfPhase, Complex.ofReal_add,
    Complex.ofReal_add, e_add,e_add,hq]
  ring

namespace Level

variable (l : Level)

lemma den_dvd24 : 24 ∣ l.den := dvd_mul_right ..

lemma den_dvd4 : 4 ∣ l.den := (by decide : 4 ∣ 24).trans l.den_dvd24

lemma basic_turns :
    binary ∈ turns l.den ∧ quarterPhase ∈ turns l.den ∧ pauli ⊆ turns l.den :=
  ⟨turns_binary l.den_dvd4, turns_chirp l.den_dvd4, turns_pauli l.den_dvd4⟩

lemma melisma_turn {A} (h : GeneratedThetaAction A) : A ∈ turns l.den := by
  induction h with
  | bin => exact l.basic_turns.1
  | quarterPhase => exact l.basic_turns.2.1
  | drum h => exact l.basic_turns.2.2 h
  | one => exact turns_one
  | mul _ _ a b => exact turns_mul a b
  | adj _ a => exact turns_star a

lemma tune_turn {A} (h : FinitePhaseMatrix l.den A) : A ∈ turns l.den := by
  obtain ⟨_, _, hz, m, rfl⟩ := h
  exact turns_smul l.den_pos.ne' hz (l.melisma_turn m)

lemma change_tip (w : l.Half) {p} (hp : p ≠ 0) {w' : Plane ℝ}
    (h : ∃ z, (2:ℝ) • w' = frac p + inc z) :
    let v := w' - w.val p
    let z := e (bracket v (w.val p))
    z ^ l.den = 1 ∧
      ∃ P, PauliShift v P ∧ FinitePhaseMatrix l.den (z • P) ∧
        ∀ τ u, raw τ u w' = raw τ u (w.val p) * (z • P) := by
  obtain ⟨z,hz⟩ := l.half_add w hp
  obtain ⟨z',hz'⟩ := h
  let v := w' - w.val p
  have e : (2:ℝ) • v = inc (z'-z) := by
    rw [smul_sub,hz',hz,inc_sub,add_sub_add_left_eq_sub]
  have c (i) : Clear 2 (v i) := clear_mk ((z'-z) i) (by push_cast; exact congrFun e i)
  obtain ⟨P,m,hP⟩ := half_turn (w.val p) v c
  have b : Clear (2*l.joint) (bracket v (w.val p)) :=
    ((c false).mul (l.clear_half w hp _)).sub ((c true).mul (l.clear_half w hp _))
  have d : 2*l.joint ∣ l.den :=
    ⟨12*l.joint, by unfold den joint; ring⟩
  rw [show w.val p + v = w' from add_sub_cancel ..] at hP
  have r := clear_root (b.mono d)
  exact ⟨r, P, m, .phase r (.drum m.1), hP⟩

lemma change_half (w w' : l.Half) (p) :
    ∃ U ∈ turns l.den, ∀ τ v, l.block w' τ v p = l.block w τ v p * U := by
  unfold block
  split
  · exact ⟨1,turns_one,fun _ _ => (mul_one _).symm⟩
  next hp =>
    obtain ⟨_,_,_,a,h⟩ := l.change_tip w hp (l.half_add w' hp)
    exact ⟨_,l.tune_turn a,h⟩

end Level

lemma move_inc (t) : LPerm ℝ γ (inc t) = inc (LPerm ℤ γ t) := by
  rw [← aspect_tilt, ← IntegralGridChange.inc_tilt]
  rfl

lemma move_frac {n : ℕ} [NeZero n] (p : Plane (ZMod n)) :
    ∃ t, LPerm ℝ γ (frac p) = frac (LPerm _ γ p) + inc t := by
  rw [← aspect_tilt, ← aspect_tilt]
  exact IntegralGridChange.frac_tilt ..

lemma Level.move_block (l : Level) (w : l.Half) (p) :
    ∃ B, FinitePhaseMatrix l.den B ∧ ∀ τ v,
      l.block w (γ • τ) (LPerm ℝ γ v) (LPerm _ γ p) * B = l.block w τ v p := by
  by_cases hp : p = 0
  · exact ⟨1,.one,fun _ _ => by simp [hp,move_zero,block]⟩
  have hp' : LPerm _ γ p ≠ 0 := by simpa only [move_zero] using (LPerm _ γ).injective.ne hp
  obtain ⟨t,ht⟩ := move_frac γ p
  obtain ⟨z,hz⟩ := l.half_add w hp
  have h : (2:ℝ) • LPerm ℝ γ (w.val p) =
      frac (LPerm _ γ p) + inc (t + LPerm _ γ z) := by
    rw [← move_smul,hz,move_add,move_inc,ht,inc_add,add_assoc]
  obtain ⟨_,_,_,m,e⟩ := l.change_tip w hp' ⟨_,h⟩
  obtain ⟨A,a,f⟩ := raw_move γ l.den_dvd24
  refine ⟨_, .mul m a.adj, fun τ v => ?_⟩
  rw [Level.block,ite_eq_right hp',Level.block,ite_eq_right hp, ← mul_assoc, ← e,
    f,mul_assoc, ← Matrix.star_eq_conjTranspose, (l.tune_turn a).1.2,mul_one]

/-! ## Translation phases -/

def hue (σ : Bool) (v w : Plane ℝ) : ℂ := e (sign σ * bracket v w : ℝ)

lemma hue_add_left (σ v v' w) :
    hue σ (v+v') w = hue σ v w * hue σ v' w := by
  rw [hue,hue,hue, ← e_add, ← Complex.ofReal_add]
  congr 2
  simp only [bracket,Pi.add_apply]
  ring

lemma hue_add_right (σ v w w') :
    hue σ v (w+w') = hue σ v w * hue σ v w' := by
  rw [hue,hue,hue, ← e_add, ← Complex.ofReal_add]
  congr 2
  simp only [bracket,Pi.add_apply]
  ring

lemma hue_move (σ v w) :
    hue σ (LPerm ℝ γ v) (LPerm ℝ γ w) = hue σ v w := by rw [hue,bracket_move]; rfl

lemma hue_int (σ t u) : hue σ (inc t) (inc u) = 1 := by
  let s : ℤ := if σ then -1 else 1
  rw [← e_int (s * (t false * u true - t true * u false)),hue]
  have h : (s:ℝ) = sign σ := by cases σ <;> simp [s,sign]
  rw [← h,bracket]
  simp only [inc]
  push_cast
  rfl

lemma Level.frequency_neg (l : Level) (σ t p) :
    l.frequency (-t) (p,σ) = hue σ (inc t) (frac p) := by
  simp [frequency,inc_neg,hue,bracket]
  ring_nf

lemma frac_zero (n : ℕ) : frac (0 : Plane (ZMod n)) = 0 := by
  ext; simp [frac,digit]

lemma Level.shift_block (l : Level) (w τ v t p) : l.block w τ (v + inc t) p =
    Matrix.diagonal (fun σ => l.frequency (-t) (p,σ)) * l.block w τ v p := by
  ext σ j : 1
  rw [Matrix.diagonal_mul,frequency_neg,block,block]
  split
  · subst p; simp [frac_zero,hue,bracket,e_zero]
  next hp =>
    obtain ⟨z,h⟩ := l.half_add w hp
    rw [raw_shift,h, ← hue,hue_add_right,hue_int,mul_one]

lemma Level.slide_block (l : Level) (w : l.Half) (p) :
    ∃ B, FinitePhaseMatrix l.den B ∧ ∀ τ v v' t, LPerm ℝ γ v = v' + inc t →
      l.block w (γ • τ) v' (LPerm _ γ p) * B =
        Matrix.diagonal (fun σ => l.frequency t (LPerm _ γ p,σ)) * l.block w τ v p := by
  obtain ⟨B,h,e⟩ := l.move_block γ w p
  refine ⟨B,h,fun τ v v' t he => ?_⟩
  rw [show v' = LPerm ℝ γ v + inc (-t) by rw [he,inc_neg,add_neg_cancel_right],
    shift_block,mul_assoc,e,neg_neg]

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
