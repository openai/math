module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.MatrixInsertion
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Conjugation
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.OrbitDensity
public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.RealMatrixAction
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Two-wire calculus

Diagonal and skew matrices, and the effect of rotations.
For diagonal pairs this controls even shear displacements using only
a bound on dilation speed (`shear_self`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec

open Filter Matrix NormedSpace OAI.NumberTheory.Transcendence.Schanuel CAT
open scoped ENNReal Topology Matrix.Norms.Frobenius ComplexConjugate

/-! ## Duality -/

theorem PairingRules.of_prerequisites : StateLaws → PairingRules := by
  intro _
  exact {
    coordinates := Complex.mul_re
    realify_action := reCoords_mulVec
    transpose_dual := fun _ hg => wirePair_mul (vet.mpr hg)
    conj_action := reCoords_star
    conj_dual := wirePair_star
    inverse := fun _ _ _ => StateSpace.wire_eq_label ..
    dial := fun x s => by
      rw [← Complex.coe_smul, StateSpace.wire_positive_scalar, neg_neg]
    shears := fun x z => by
      simp [StateSpace.wire_eq_label,upper_inv,lower_inv]
      simp [lower]
    neg_norm := norm_neg }

/-! ## Two-by-two -/

def split (u v : ℂ) : Two := diagonal (pick u v)

lemma split_eq (u v : ℂ) : split u v = twoByTwo u 0 0 v := by
  ext (_|_) (_|_) : 2 <;> simp [split,pick,twoByTwo]

def cross : Two := twoByTwo 0 1 1 0

lemma star_cross : star cross = cross := by simp [cross,two_star]

lemma cross_square : cross * cross = 1 := by simp [cross,two_mul,two_one]

lemma cayley_cross : cayley * cross = signature * cayley := by
  simp [cross,cayley,signature_eq,two_mul]

lemma vet_split {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    (split u v).det ≠ 0 := by simp [split_eq,two_det,hu,hv]

lemma split_upper {u v : ℂ} (hu : u ≠ 0) (z : ℂ) :
    upper z * split u v = split u v * upper (v / u * z) := by
  simp [upper_two,split_eq,two_mul,two_inj]
  field_simp

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma vet_unitary {g : Matrix ι ι ℂ} (hg : star g * g = 1) : g.det ≠ 0 := by
  have h := congrArg det hg
  rw [det_mul,det_one] at h
  exact right_ne_zero_of_mul (by rw [h]; simp)

lemma transpose_inv_unitary {g : Matrix ι ι ℂ} (hg : star g * g = 1) :
    star (g⁻¹.transpose) * g⁻¹.transpose = 1 := by
  rw [Matrix.inv_eq_left_inv hg]
  have e : star (star g).transpose = g.transpose := by change (star (star g)).transpose = _; simp
  rw [e, ← transpose_mul, hg, transpose_one]

variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} [StateLaws]
  {a b : ComplexState A t Unit} {B : ℝ}

lemma constant_wire (ha : a.Maxwell) {g : Matrix ι ι ℂ} (hg : star g * g = 1) :
    (StateSpace.cfamily (fun _ => a)).wire g = StateSpace.cfamily fun _ => a := by
  rw [StateSpace.wire_eq_label, SweepEstimates.cfamily_const_label ha (transpose_inv_unitary hg)]

lemma equal_wire (ha : a.Maxwell) {g : Two} (hg : star g * g = 1) :
    (pair a a).wire g = pair a a := by
  rw [pair, show pick a a = fun _ => a from funext (Bool.rec rfl rfl), constant_wire ha hg]

lemma equal_skew (ha : a.Maxwell) {u : Two} (h : star u = -u) :
    OrbitDisplacementBound (pair a a) u 0 := by intro s; simp [sway,equal_wire ha (exp_unitary h s)]

lemma sway_semiconj {g u v : Matrix ι ι ℂ} (h : SemiconjBy g u v)
    (hg : g.det ≠ 0) (hu : u.det ≠ 0) (hv : v.det ≠ 0)
    (x : ComplexState A t ι) :
    sway (x.wire g) v = sway x u := by
  rw [sway, ← StateSpace.wire_mul hv hg, ← h.eq, StateSpace.wire_mul hg hu,
    (StateSpace.isometry_wire hg).dist_eq, sway]

lemma equal_semiconj (ha : a.Maxwell) {g u v : Two} (h : SemiconjBy g u v)
    (hg : star g * g = 1) (s : ℝ) :
    sway (pair a a) (exp (s • v)) = sway (pair a a) (exp (s • u)) := by
  let := NormedAlgebra.restrictScalars ℚ ℝ Two
  have := sway_semiconj ((h.smul_right s).exp_right) (vet_unitary hg) (vet_exp _) (vet_exp _) (pair a a)
  rwa [equal_wire ha hg] at this

lemma cross_sway (sp : UnitaryActionLaws) (ha : a.Maxwell) (s : ℝ) :
    sway (pair a a) (exp (s • cross)) = sway (pair a a) (exp (s • signature)) :=
  (equal_semiconj ha cayley_cross sp.cayley_unitary s).symm

lemma split_wire (a b : ComplexState A t Unit) {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    (pair a b).wire (split u v) = pair (a.wire (u • 1)) (b.wire (v • 1)) := by
  rw [pair, split, StateSpace.wire_diagonal_cfamily _ (Bool.rec hu hv), pair]
  congr; funext i; cases i <;> rfl

lemma phase_fix (ha : a.Maxwell) (hb : b.Maxwell) {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (pair a b).wire (split u v) = pair a b := by
  have nu : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; simp)
  have nv : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; simp)
  rw [split_wire _ _ nu nv, ha.wire_scalar nu, hb.wire_scalar nv, hu, hv]
  simp [StateSpace.dial_zero]

lemma dial_wire (a b : ComplexState A t Unit) (s r : ℝ) :
    (pair a b).wire (split (Real.exp s) (Real.exp r)) = pair (a.dial (-s)) (b.dial (-r)) := by
  rw [split_wire, StateSpace.wire_positive_scalar, StateSpace.wire_positive_scalar] <;> simp

/-- As `move_phase`, with choice of which wire for the phase. -/
lemma single_phase (h : a.Maxwell ∨ b.Maxwell) {z w : ℂ} (he : ‖z‖ = ‖w‖) :
    move a b z = move a b w := by
  obtain rfl | hz := eq_or_ne z 0
  · simp at he; rw [norm_eq_zero.mp he.symm]
  have hw := norm_ne_zero_iff.mp (he ▸ norm_ne_zero_iff.mpr hz)
  suffices ∃ u v : ℂ, u ≠ 0 ∧ v ≠ 0 ∧ v / u * z = w ∧
      a.wire (u • 1) = a ∧ b.wire (v • 1) = b by
    obtain ⟨u,v,hu,hv,e,fu,fv⟩ := this
    have := sway_semiconj (split_upper hu z).symm (vet_split hu hv)
      (vet_upper _) (vet_upper _) (pair a b)
    rwa [split_wire a b hu hv, fu, fv, e] at this
  rcases h with ha | hb
  · refine ⟨_, _, div_ne_zero hz hw, one_ne_zero, by field_simp, ?_, by simp [StateSpace.wire_one]⟩
    rw [ha.wire_scalar (div_ne_zero hz hw), norm_div, he]
    simp [hw,StateSpace.dial_zero]
  · refine ⟨_, _, one_ne_zero, div_ne_zero hw hz, by field_simp, by simp [StateSpace.wire_one], ?_⟩
    rw [hb.wire_scalar (div_ne_zero hw hz), norm_div, ← he]
    simp [hz,StateSpace.dial_zero]

lemma move_phase (ha : a.Maxwell) (hb : b.Maxwell) {z w : ℂ} (h : ‖z‖ = ‖w‖) :
    move a b z = move a b w := by
  -- keeping symmetric hypothesis list
  have h' : a.Maxwell ∧ b.Maxwell := ⟨ha,hb⟩
  exact single_phase (.inl h'.1) h

lemma shear_limit (ha : a.Maxwell) (hb : b.Maxwell) :
    Tendsto (fun z => ENNReal.ofReal (move a b z / ‖z‖)) (𝓝[≠] 0) (𝓝 (shearSpeed a b)) :=
  shear_rate fun _ _ => move_phase ha hb

lemma lower_limit (ha : a.Maxwell) (hb : b.Maxwell) :
    Tendsto (fun z => ENNReal.ofReal (dist ((pair a b).wire (lower z)) (pair a b) / ‖z‖))
      (𝓝[≠] 0) (𝓝 (shearSpeed b a)) := by
  simp_rw [lower_eq]; exact shear_limit hb ha

lemma move_dial (a b : ComplexState A t Unit) (s r : ℝ) (z : ℂ) :
    move (a.dial s) (b.dial r) z = move a b ((Real.exp (s-r)) * z) := by
  have q : (Real.exp (s-r) : ℂ) = (Real.exp (-r) : ℂ) / (Real.exp (-s) : ℂ) := by
    rw [← Complex.ofReal_div, ← Real.exp_sub]
    congr 2; ring
  have := sway_semiconj (split_upper (u := Real.exp (-s)) (v := Real.exp (-r)) (by simp) z).symm
    (vet_split (by simp) (by simp)) (vet_upper _) (vet_upper _) (pair a b)
  rwa [dial_wire, neg_neg, neg_neg, ← q] at this

lemma shear_dial (h : ShearBound a b B) (s r : ℝ) :
    ShearBound (a.dial s) (b.dial r) (Real.exp (s-r) * B) := by
  refine ⟨mul_nonneg (by positivity) h.1, fun z => ?_⟩
  rw [← move, move_dial]
  exact (h.2 _).trans (by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    ← mul_assoc,mul_comm B])

lemma shear_conj (h : ShearBound a b B) : ShearBound a.conj b.conj B := by
  refine ⟨h.1, fun z => ?_⟩
  have e : (upper (conj z)).map (starRingEnd ℂ) = upper z := by
    ext (_|_) (_|_) : 2 <;> simp [upper]
  rw [← e, ← StateSpace.conj_pair, ← StateSpace.conj_wire (vet_upper _), StateSpace.isometry_conj.dist_eq]
  simpa using h.2 (conj z)

lemma dist_pair (a b c d : ComplexState A t Unit) :
    dist (pair a b) (pair c d)^2 = dist a c^2 + dist b d^2 := by
  simp [pair, StateSpace.cfamily, (StateSpace.isometry_creindex _).dist_eq, StateSpace.sq_cpile, pick, add_comm]

lemma pair_chord (a b c d : ComplexState A t Unit) (r : unitInterval) :
    chord (pair a b) (pair c d) r = pair (chord a c r) (chord b d r) := by
  simp only [pair, StateSpace.cfamily, ← (StateSpace.isometry_creindex _).map_chord, StateSpace.chord_cpile]
  congr; funext i; cases i <;> rfl

omit [Digit] [StateLaws] in
lemma signature_exp (s : ℝ) :
    exp (s • signature) = split (Real.exp s) (Real.exp (-s)) := by
  rw [signature, ← diagonal_smul, Matrix.exp_diagonal, split]
  congr; funext i; cases i <;> simp [pick, Complex.exp_eq_exp_ℂ]

lemma signature_pair (a b : ComplexState A t Unit) (s : ℝ) :
    (pair a b).wire (exp (s • signature)) = pair (a.dial (-s)) (b.dial s) := by
  rw [signature_exp, dial_wire, neg_neg]

lemma cross_square_move (sp : UnitaryActionLaws) (ha : a.Maxwell) (s : ℝ) :
    sway (pair a a) (exp (s • cross)) ^ 2 = 2 * dist (a.dial s) a ^ 2 := by
  rw [cross_sway sp ha, sway, signature_pair, dist_pair, _root_.two_mul]
  rw [← zero_sub s, ← dial_sep, StateSpace.dial_zero, dist_comm]

lemma cross_thrust (sp : UnitaryActionLaws) (ha : a.Maxwell) (hd : DilationSpeedBound a B) :
    OrbitDisplacementBound (pair a a) cross (2 * B) := by
  intro s
  have := hd.1
  rw [mul_left_comm, mul_comm |s|]
  apply le_of_sq_le_sq _ (by positivity)
  rw [cross_square_move sp ha, mul_pow]
  gcongr
  · norm_num
  · exact hd.2 s

lemma shear_self (sp : UnitaryActionLaws) (ha : a.Maxwell) (hd : DilationSpeedBound a B) :
    ShearBound a a B := by
  let e := single false true (1 : ℂ)
  let v := e - (1/2 : ℝ) • cross
  have k : star v = -v := by
    ext (_|_) (_|_) : 2 <;>
      norm_num [v,e,cross,twoByTwo,Matrix.star_apply]
  have h : OrbitDisplacementBound (pair a a) e B := by
    have := (equal_skew ha k).add ((cross_thrust sp ha hd).smul (1/2))
    rw [show v + (1/2:ℝ) • cross = e from sub_add_cancel .., zero_add] at this
    exact this.mono (by rw [← mul_assoc]; norm_num)
  refine ⟨hd.1, fun z => ?_⟩
  rw [← move, move_phase ha ha (w := ‖z‖ • (1:ℂ)) (by simp), mul_comm]
  have h' := h ‖z‖
  rw [abs_of_nonneg (norm_nonneg _), upper_exp] at h'
  exact h'

lemma shear_self_two (sp : UnitaryActionLaws) (ha : a.Maxwell) (hd : DilationSpeedBound a B) :
    ShearBound a a (2 * B) :=
  shear_mono (shear_self sp ha hd) (by linarith [hd.1])

lemma pair_self (sp : UnitaryActionLaws) (ha : a.Maxwell) (hd : DilationSpeedBound a B) :
    OrbitBound (pair a a) (8 * B) := by
  have hs := shear_self sp ha hd
  exact OrbitBound_mono (pair_of ha ha hd hd hs hs) (by linarith [hd.1])

lemma localized_shear (sp : UnitaryActionLaws) (ha : a.Maxwell) (hl : a.Localized) :
    ShearBound a a (200 * t.width) := by
  convert shear_self_two sp ha (local_dial ha hl) using 1
  ring

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec
