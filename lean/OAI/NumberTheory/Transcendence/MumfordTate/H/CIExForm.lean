module

public import OAI.NumberTheory.Transcendence.Arith.Gauge.NF
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import OAI.NumberTheory.Transcendence.Arith.Geometry.MinimaBasic
import OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws
import OAI.NumberTheory.Transcendence.Arith.Place.Value
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Dynamics.Newton


noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.CI.Ex

open Arith Filter Matrix

variable {K I : Type} [Fintype I] [DecidableEq I]

public section
variable [CommRing K]

@[expose] def transform (P Q : Matrix I I K) : Matrix I I K :=
  Pᵀ * Q * P

omit [DecidableEq I] in
lemma map_transform {L : Type} [CommRing L] (f : K →+* L) (P Q : Matrix I I K) :
    (transform P Q).map f = transform (P.map f) (Q.map f) := by
  rw [transform, transform, Matrix.map_mul, Matrix.map_mul, transpose_map]

omit [DecidableEq I] in
lemma transform_mul (P P' Q : Matrix I I K) :
    transform (P * P') Q = transform P' (transform P Q) := by
  simp [transform, mul_assoc]

@[simp] lemma transform_one (Q : Matrix I I K) : transform 1 Q = Q := by
  simp [transform]

lemma det_transform (P Q : Matrix I I K) :
    (transform P Q).det = P.det ^ 2 * Q.det := by
  simp only [transform, det_mul, det_transpose]
  ring

omit [DecidableEq I] in
lemma transform_symm (P : Matrix I I K) {Q : Matrix I I K} (h : Q.IsSymm) :
    (transform P Q).IsSymm := by
  simp [Matrix.IsSymm, transform, mul_assoc, h.eq]

@[expose] def Congr (A B : Matrix I I K) :=
  ∃ P : GL I K, transform P A = B

lemma Congr.symm {A B : Matrix I I K} (h : Congr A B) : Congr B A := by
  obtain ⟨P, rfl⟩ := h
  refine ⟨P⁻¹, ?_⟩
  rw [← transform_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, transform_one]

lemma Congr.trans {A B C : Matrix I I K} (h : Congr A B) (g : Congr B C) : Congr A C := by
  obtain ⟨P, rfl⟩ := h
  obtain ⟨R, rfl⟩ := g
  exact ⟨P * R, transform_mul ..⟩

end

variable [Field K]

namespace FormReduction
section Weight
open Polynomial Algebra

/-- Square root near 1, by nilpotent Newton as in Mathlib's
Jordan-Chevalley construction. -/
lemma sqrt_aux {R : Type*} [CommRing R] (h2 : IsUnit (2 : R)) {a : R}
    (ha : IsNilpotent (a - 1)) : ∃ b, b ^ 2 = a := by
  obtain ⟨b, ⟨-, hb⟩, -⟩ := existsUnique_nilpotent_sub_and_aeval_eq_zero
    (x := (1 : R)) (P := X^2 - C a) (by simpa using ha.neg) (by simpa [one_add_one_eq_two] using h2)
  exact ⟨b, by simpa [sub_eq_zero] using hb⟩

lemma sqrt_nil [CharZero K] {S : Type*} [Ring S] [Algebra K S] {a : S}
    (ha : IsNilpotent (a - 1)) :
    ∃ b ∈ K[a], b ^ 2 = a := by
  let x : K[a] := ⟨a, self_mem_adjoin_singleton K a⟩
  have hx : IsNilpotent (x - 1) := by
    obtain ⟨n, hn⟩ := ha
    exact ⟨n, Subtype.ext hn⟩
  have h : IsUnit (2 : K[a]) := by
    have hk : IsUnit (2 : K) := isUnit_iff_ne_zero.mpr (by norm_num)
    convert hk.map (algebraMap K K[a]) using 1
    exact (map_ofNat _ _).symm
  obtain ⟨b, hb⟩ := sqrt_aux h hx
  exact ⟨b, b.2, congrArg Subtype.val hb⟩

lemma adj {A L : Matrix I I K} (h : Lᵀ * A = A * L) {x} (hx : x ∈ K[L]) :
    xᵀ * A = A * x := by
  induction hx using adjoin_induction with
  | mem y hy => rw [Set.mem_singleton_iff] at hy; rw [hy]; exact h
  | algebraMap y =>
    rw [Algebra.algebraMap_eq_smul_one, transpose_smul, transpose_one,
      smul_mul_assoc, mul_smul_comm, mul_one, one_mul]
  | add _ _ _ _ ha hb => rw [transpose_add, add_mul, ha, hb, mul_add]
  | mul a b ha hb h1 h2 =>
    have e : a * b = b * a := congrArg Subtype.val
      (mul_comm (⟨a, ha⟩ : K[L]) ⟨b, hb⟩)
    rw [transpose_mul, mul_assoc, h1, ← mul_assoc, h2, mul_assoc, e]

lemma congr_of_det [CharZero K] {A B : Matrix I I K} (ha : A.IsSymm) (hb : B.IsSymm)
    (ha' : A.det ≠ 0) (hb' : B.det ≠ 0)
    (h : ∀ t : K, (t • A - B).det = ((t - 1) • A).det) :
    Congr A B := by
  let L := A⁻¹ * B
  have e : A * L = B := A.mul_nonsing_inv_cancel_left B (isUnit_iff_ne_zero.mpr ha')
  have cp : L.charpoly = (X - 1) ^ Fintype.card I := by
    refine Polynomial.funext fun t => ?_
    have eq : scalar I t = t • (1 : Matrix I I K) := by
      ext i j
      simp [scalar_apply, diagonal_apply, Matrix.one_apply]
    rw [eval_pow, eval_sub, eval_X, eval_one, eval_charpoly, eq]
    apply mul_left_cancel₀ ha'
    rw [← det_mul, mul_sub, e, mul_smul_comm, mul_one, h, det_smul, mul_comm]
  have hL : Lᵀ * A = A * L := by
    rw [e]
    exact (by simpa only [transpose_mul, ha.eq, hb.eq] using congrArg transpose e)
  have hn := aeval_self_charpoly L
  rw [cp, map_pow, map_sub, aeval_X, map_one] at hn
  obtain ⟨P, hP, hp⟩ := sqrt_nil (K := K) ⟨_, hn⟩
  have eq : transform P A = B := by rw [transform, adj hL hP, mul_assoc, ← sq, hp, e]
  have hdet : P.det ≠ 0 := by
    rw [← eq, det_transform] at hb'
    exact fun h => hb' (by simp [h])
  have hu : IsUnit P := (isUnit_iff_isUnit_det P).mpr (isUnit_iff_ne_zero.mpr hdet)
  exact ⟨hu.unit, eq⟩

/-- If two symmetric matrices have the same low-weight signature
and entries of negative weight vanish, they are already congruent. -/
lemma congr_of_weight [CharZero K] {A B : Matrix I I K} (ha : A.IsSymm) (hb : B.IsSymm)
    (ha' : A.det ≠ 0) (hb' : B.det ≠ 0) (w : I → ℝ)
    (hz : ∀ i j, w i + w j < 0 → A i j = 0 ∧ B i j = 0)
    (he : ∀ i j, w i + w j ≤ 2 * ∑ k, w k → A i j = B i j) :
    Congr A B := by
  refine congr_of_det ha hb ha' hb' fun t => ?_
  simp only [det_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun σ _ => congrArg (_ • ·) ?_
  by_cases h : ∀ i, 0 ≤ w (σ i) + w i
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hw := Finset.single_le_sum (fun j _ => h j) hi
    rw [Finset.sum_add_distrib, Equiv.sum_comp σ, ← two_mul] at hw
    rw [← he _ _ hw, sub_mul, one_mul]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    obtain ⟨z, z'⟩ := hz _ _ hi
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [z, z'])).trans
      (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [z])).symm

end Weight

open Module Real

/-- Columns of a frame. -/
def frame (b : Basis I K (I → K)) : Matrix I I K := (Pi.basisFun K I).toMatrix b

lemma det_frame_ne (b : Basis I K (I → K)) : (frame b).det ≠ 0 :=
  ((Pi.basisFun K I).isUnit_det b).ne_zero

lemma transform_frame_det_ne {Q : Matrix I I K} (h : Q.det ≠ 0)
    (b : Basis I K (I → K)) : (transform (frame b) Q).det ≠ 0 := by
  rw [det_transform]
  exact mul_ne_zero (pow_ne_zero _ (det_frame_ne b)) h

lemma transform_frame (Q : Matrix I I K) (b : Basis I K (I → K)) (i j) :
    transform (frame b) Q i j = Q.toBilin' (b i) (b j) := by
  rw [toBilin'_apply, Finset.sum_comm]
  simp only [transform, frame, Matrix.mul_apply, transpose_apply, Basis.toMatrix_apply,
    Pi.basisFun_repr, Finset.sum_mul]

lemma exists_frame {P : Matrix I I K} (hp : P.det ≠ 0) :
    ∃ b, frame b = P := by
  have e : (Pi.basisFun K I).toMatrix (fun j i => P i j) = P := by
    ext; rw [Basis.toMatrix_apply, Pi.basisFun_repr]
  obtain ⟨b, hb⟩ := Gauge.exists_basis_det (Pi.basisFun K I) (x := fun j i => P i j)
    (by simpa only [Basis.det_apply, e] using hp)
  exact ⟨b, by rw [frame, hb, e]⟩

def idx (I K : Type) [Fintype I] [Field K] :
    I ≃ Fin (finrank K (I → K)) :=
  Fintype.equivFinOfCardEq (by simp)

variable [NumberField K]

lemma diagonal {Q : Matrix I I K} (h : Q.IsSymm) :
    ∃ b : Basis I K (I → K), ∀ i j, i ≠ j → Q.toBilin' (b i) (b j) = 0 := by
  have hs : LinearMap.IsSymm Q.toBilin' := by
    refine ⟨fun x y => ?_⟩
    rw [RingHom.id_apply, toBilin'_apply, toBilin'_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [h.apply i j]; ring
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis hs
  refine ⟨b.reindex (idx I K).symm, fun i j hij => ?_⟩
  rw [Basis.reindex_apply, Basis.reindex_apply]
  exact hb ((idx I K).injective.ne hij)

/-- On each place, normalize by squares up to bounded cost. -/
lemma square_normalize (v : Place K) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : K, ∃ a : Kˣ, v.abv (a.val ^ 2 * x) ≤ 1 ∧
      (a.val ^ 2 * x ≠ 0 → r ≤ v.abv (a.val ^ 2 * x)) := by
  obtain ⟨t, ht⟩ := v.exists_one_lt_abv
  have ht' : 1 < v.abv (t^2) := by rw [map_pow]; exact one_lt_pow₀ ht (by decide)
  have hp := zero_lt_one.trans ht'
  refine ⟨_, inv_pos.mpr hp, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl|hx
  · exact ⟨1, by simp⟩
  have hx' := v.abv.pos hx
  obtain ⟨n, hn, hn'⟩ := exists_mem_Ico_zpow (inv_pos.mpr hx') ht'
  refine ⟨Units.mk0 (t ^ n) (zpow_ne_zero _ (v.abv.pos_iff.mp (zero_lt_one.trans ht))), ?_⟩
  rw [Units.val_mk0, map_mul, sq, ← mul_zpow, ← sq, map_zpow₀]
  refine ⟨(le_div_iff₀ hx').mp (by rwa [one_div]), fun _ => ?_⟩
  rw [zpow_add_one₀ hp.ne'] at hn'
  rw [inv_le_iff_one_le_mul₀ hp, mul_right_comm, ← inv_le_iff_one_le_mul₀ hx']
  exact hn'.le

/-- Local boundedness condition in a frame; c is the determinant budget. -/
def Bound (Q : Matrix I I K) (v : Place K) (c : ℝ) (b : Basis I K (I → K)) :=
  (∀ i j, v.abv (transform (frame b) Q i j) ≤ 1) ∧
    -log (v.abv (transform (frame b) Q).det) ≤ c

lemma bound_some (v : Place K) :
    ∃ c, ∀ Q : Matrix I I K, Q.IsSymm → Q.det ≠ 0 → ∃ b, Bound Q v c b := by
  obtain ⟨r, hr, h⟩ := square_normalize v
  refine ⟨-log (r ^ Fintype.card I), fun Q hs hd => ?_⟩
  obtain ⟨b, hb⟩ := diagonal hs
  choose a h₁ h₂ using fun i => h (Q.toBilin' (b i) (b i))
  let d i := (a i).val ^ 2 * Q.toBilin' (b i) (b i)
  have e : transform (frame (b.unitsSMul a)) Q = Matrix.diagonal d := by
    ext i j
    rw [transform_frame, Basis.unitsSMul_apply, Basis.unitsSMul_apply, diagonal_apply,
      Units.smul_def, Units.smul_def, map_smul, map_smul, LinearMap.smul_apply]
    split
    · subst j; simp only [d, smul_eq_mul, sq, mul_assoc]
    · rename_i hn
      rw [hb _ _ hn, smul_zero, smul_zero]
  refine ⟨b.unitsSMul a, fun i j => ?_, ?_⟩
  · rw [e, diagonal_apply]
    split
    · exact h₁ _
    · simp
  · have ne := transform_frame_det_ne hd (b.unitsSMul a)
    rw [e, det_diagonal] at ne ⊢
    rw [neg_le_neg_iff, map_prod]
    refine log_le_log (pow_pos hr _) ?_
    rw [← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => hr.le)
      (fun i hi => h₂ i (Finset.prod_ne_zero_iff.mp ne i hi))

end FormReduction

variable [NumberField K]

/-- Under some local coordinate change, entries integral and determinant unit. -/
@[expose] public def Unimodular (Q : Matrix I I K) (v : FinPlace K) :=
  ∃ P : Matrix I I v.place.Completion,
    let B := transform P (Q.map (algebraMap K _))
    (∀ i j, ‖B i j‖ ≤ 1) ∧ ‖B.det‖ = 1

namespace FormReduction

open Module Real

lemma bound_zero {Q : Matrix I I K} {v : FinPlace K} (h : Unimodular Q v) :
    ∃ b, Bound Q v.place 0 b := by
  let f := algebraMap K v.place.Completion
  have hd : DenseRange (fun P : Matrix I I K => P.map f) :=
    DenseRange.piMap (fun _ : I => DenseRange.piMap (fun _ : I => v.place.denseRange_algebraMap))
  let F (P) := transform P (Q.map f)
  let S := {P | (∀ i j, ‖F P i j‖ ≤ 1) ∧ ‖(F P).det‖ = 1}
  have ho : IsOpen S := by
    have hF : Continuous F := by unfold F transform; fun_prop
    simp only [S, Set.ofPred_and, Set.ofPred_forall]
    apply IsOpen.inter
    · refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
      simpa only [Metric.closedBall, dist_zero_right, Set.preimage_ofPred_eq] using
        (IsUltrametricDist.isOpen_closedBall 0 one_ne_zero).preimage (hF.matrix_elem i j)
    · simpa only [Metric.sphere, dist_zero_right, Set.preimage_ofPred_eq] using
        (IsUltrametricDist.isOpen_sphere 0 one_ne_zero).preimage hF.matrix_det
  obtain ⟨P, h1, h2⟩ := hd.exists_mem_open ho h
  have e : F (P.map f) = (transform P Q).map f := (map_transform f P Q).symm
  have h2' : v.place.abv (transform P Q).det = 1 := by
    rw [e] at h2
    rw [← Place.norm_algebraMap, RingHom.map_det]
    exact h2
  have hp : P.det ≠ 0 := fun hp => by simp [det_transform, hp] at h2'
  obtain ⟨b, rfl⟩ := exists_frame hp
  rw [e] at h1
  exact ⟨b, fun i j => by rw [← Place.norm_algebraMap]; exact h1 i j,
    by rw [h2', log_one, neg_zero]⟩

open Gauge

lemma budget {α : Type*} (Q : α → Matrix I I K)
    (hs : ∀ n, (Q n).IsSymm) (hd : ∀ n, (Q n).det ≠ 0)
    (h : ∀ᶠ v in cofinite, ∀ n, Unimodular (Q n) v) :
    ∃ c, Light c ∧ ∀ v n, ∃ b, Bound (Q n) v (c v) b := by
  apply exists_light_of_eventually (R := fun v c => ∀ n, ∃ b, Bound (Q n) v c b)
  · intro v
    obtain ⟨c, hc⟩ := bound_some (I := I) v
    exact ⟨c, fun n => hc _ (hs n) (hd n)⟩
  · exact Place.eventually_iff_fin.mpr (h.mono (fun v hv n => bound_zero (hv n)))

def gauge (b : Place K → Basis I K (I → K)) (v : Place K) (x : I → K) :=
  Gauge.sup v ((b v).repr x)

variable {Q : Matrix I I K} {c : Place K → ℝ} {b : Place K → Basis I K (I → K)}

lemma choose_frames (hd : Q.det ≠ 0) (hc : Light c) (h : ∀ v, ∃ b, Bound Q v (c v) b) :
    ∃ b, Good (gauge b) ∧ ∀ v, Bound Q v (c v) (b v) := by
  classical
  choose b₀ hb using h
  let a := Pi.basisFun K I
  let b v := if Bound Q v (c v) a then a else b₀ v
  refine ⟨b, ?_, fun v => by unfold b; split; exact ‹_›; exact hb v⟩
  apply good_of_eventuallyEq (fun v => (good_repr (b v)).isGauge v) (good_repr a)
  have hv : ∀ᶠ v : Place K in cofinite, ∀ i j, v.abv (Q i j) ≤ 1 :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => Place.eventually_le_one _
  filter_upwards [hv, hc.eventually, Place.eventually_one hd] with v hv₁ hv₂ hv₃
  have hbound : Bound Q v (c v) a := by
    have : frame a = 1 := Basis.toMatrix_self _
    rw [Bound, this, transform_one, hv₃, hv₂, log_one, neg_zero]
    exact ⟨hv₁, le_rfl⟩
  rw [show b v = a from ite_eq_left hbound]

lemma cost_le (hd : Q.det ≠ 0) (hc : Light c) (hg : Good (gauge b))
    (h : ∀ v, Bound Q v (c v) (b v)) :
    2 * cost (gauge b) ≤ mean c := by
  let a := Pi.basisFun K I
  rw [← add_zero (mean c)]
  refine ((hg.hasMean_logDet a).const_mul 2).le (hc.hasMean.add (hasMean_log Q.det)) ?_
  intro v
  have hu := (hg.isGauge v).logDet_le_zero (b v) (fun i => by
    apply Gauge.sup_le zero_le_one
    intro j
    rw [Basis.repr_self, Finsupp.single_apply]
    split <;> simp)
  have hl := (h v).2
  rw [(hg.isGauge v).logDet_change a (b v)] at hu
  rw [det_transform, map_mul, log_mul, map_pow, log_pow, Nat.cast_ofNat] at hl
  · have : a.det (b v) = (frame (b v)).det := a.det_apply _
    rw [this, abv_place] at hu
    rw [abv_place]
    linarith only [hu, hl]
  · exact (v.abv.pos (pow_ne_zero _ (det_frame_ne _))).ne'
  · exact (v.abv.pos hd).ne'

omit [DecidableEq I] in
lemma rounds (b : Place K → Basis I K (I → K)) : Rounds (gauge b) 0 := by
  refine ⟨light_zero, fun _ => le_rfl, fun v _ x => ?_⟩
  obtain ⟨a, ha⟩ := sup_mem_value v ((b v).repr x)
  exact ⟨a, by simp [ha, gauge]⟩

/-- In a global frame with small columns, bound the entries adelically. -/
lemma entry_bound (h : ∀ v, Bound Q v (c v) (b v)) (a : Basis I K (I → K))
    (m : I → ℝ) (ha : ∀ i, a i ∈ ball (gauge b) (m i)) (i j) :
    transform (frame a) Q i j ∈ ball (fun v : Place K => abv v)
      ((m i + log (Fintype.card I)) + (m j + log (Fintype.card I))) := by
  intro v
  let T := (b v).toMatrix a
  have ht (i k) : v.abv (T k i) ≤ exp (arch v (m i)) :=
    le_trans (by
      change v.abv ((b v).toMatrix a k i) ≤ _
      rw [Basis.toMatrix_apply]
      exact Gauge.le_sup v ((b v).repr (a i)) k) (ha i v)
  have e : frame a = frame (b v) * T :=
    (Basis.toMatrix_mul_toMatrix ..).symm
  let s := log (Fintype.card I)
  rw [e, transform_mul, transform]
  simp only [Matrix.mul_apply, Finset.sum_mul, transpose_apply]
  rw [show m i + s + (m j + s) = s + (s + (m i + m j)) by ring]
  simp only [arch_add, exp_add]
  refine (isSeminorm_abv v).sum_bound' (by positivity) (fun l => ?_)
  refine (isSeminorm_abv v).sum_bound' (by positivity) (fun k => ?_)
  rw [map_mul, map_mul]
  refine mul_le_mul ?_ (ht j l) ((abv v).nonneg _) (exp_pos _).le
  exact (mul_le_of_le_one_right ((abv v).nonneg _) ((h v).1 k l)).trans (ht i k)

variable [MinkowskiLaws.{0, 0}]

/-- A uniform bound for the sum of weights. -/
def total (I : Type) [Fintype I] (c : Place K → ℝ) :=
  mean c / 2 +
    finrank K (I → K) * loss (finrank K (I → K)) (0 : Place K → ℝ) +
    Fintype.card I * (fieldLoss K + mean (0 : Place K → ℝ) + log (Fintype.card I))

lemma small (hd : Q.det ≠ 0) (hc : Light c) (hb : ∀ v, ∃ b, Bound Q v (c v) b) :
    ∃ (a : Basis I K (I → K)) (w : I → ℝ), ∑ i, w i ≤ total I c ∧
      ∀ i j, transform (frame a) Q i j ∈ ball (fun v : Place K => abv v) (w i + w j) := by
  obtain ⟨b, hg, h⟩ := choose_frames hd hc hb
  -- Choose a short basis as in Curves/RCost/Standard/Many.
  obtain ⟨d, -, hd'⟩ := (MinkowskiLaws.discrete hg).exists_basis rfl
  let D := d.reindex (idx I K).symm
  choose k hk hmem using fun i => MinkowskiLaws.represent hg (rounds b) (D i)
  let a := D.unitsSMul (fun i => Units.mk0 _ (hk i))
  let m i := height (gauge b) (D i) + fieldLoss K + mean (0 : Place K → ℝ)
  refine ⟨a, _, ?_, entry_bound h a m (fun i => by
    rw [show a = D.unitsSMul _ from rfl, Basis.unitsSMul_apply]
    exact hmem i)⟩
  simp only [m, add_assoc]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [total, add_assoc (fieldLoss K)]
  apply add_le_add_left
  simp only [D, Basis.reindex_apply, Equiv.symm_symm]
  rw [(idx I K).sum_comp (fun i => height (gauge b) (d i))]
  simp_rw [hd']
  rw [Fin.sum_univ_eq_sum_range]
  have hcost : cost (gauge b) ≤ mean c / 2 :=
    (le_div_iff₀' (by norm_num : (0:ℝ) < 2)).mpr (cost_le hd hc hg h)
  exact (sub_le_iff_le_add'.mp (MinkowskiLaws.sum_minHeight hg (rounds b)).2).trans
    (add_le_add_left hcost _)

omit [MinkowskiLaws.{0, 0}] [NumberField K] in
lemma congr_frame (a : Basis I K (I → K)) (Q : Matrix I I K) :
    Congr Q (transform (frame a) Q) := by
  have h : IsUnit (frame a) := (isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (det_frame_ne a))
  exact ⟨h.unit, rfl⟩

end FormReduction

open FormReduction Gauge Real

/-- Finiteness up to linear coordinate changes. -/
public theorem finite_form [MinkowskiLaws.{0, 0}] {α : Type*} (Q : α → Matrix I I K)
    (hs : ∀ n, (Q n).IsSymm) (hd : ∀ n, (Q n).det ≠ 0)
    (h : ∀ᶠ v in cofinite, ∀ n, Unimodular (Q n) v) :
    ∃ (T : Type) (_ : Finite T) (code : α → T),
      ∀ n m, code n = code m → Congr (Q n) (Q m) := by
  obtain ⟨c, hc, hb⟩ := budget Q hs hd h
  choose a w hsum hw using fun n => small (hd n) hc (fun v => hb v n)
  let B n := transform (frame (a n)) (Q n)
  let D := max (2 * total I c) 0
  let S := ball (fun v : Place K => abv v) D
  have : Finite S := MinkowskiLaws.finite good_abv _
  refine ⟨I → I → S → Prop, inferInstance,
    fun n i j x => B n i j = x, fun n m e => ?_⟩
  suffices g : Congr (B n) (B m) from
    (congr_frame ..).trans (g.trans (congr_frame ..).symm)
  have eq (i j) (hle : w n i + w n j ≤ D) : B n i j = B m i j :=
    have hm : B n i j ∈ S := fun v =>
      (hw n i j v).trans (exp_le_exp.mpr (arch_mono v hle))
    (Eq.mp (congrFun (congrFun (congrFun e i) j) ⟨_, hm⟩)
      (rfl : B n i j = B n i j) : B m i j = B n i j).symm
  refine congr_of_weight (transform_symm _ (hs _)) (transform_symm _ (hs _))
    (transform_frame_det_ne (hd _) _) (transform_frame_det_ne (hd _) _) (w n) ?_ ?_
  · intro i j hneg
    have he := eq i j (hneg.le.trans (le_max_right _ _))
    have hz : B n i j = 0 := by
      by_contra hn
      have hle := MinkowskiLaws.height_le good_abv (hw n i j) hn
      rw [height, Laws.product_formula] at hle
      exact hneg.not_ge hle
    exact ⟨hz, he.symm.trans hz⟩
  · exact fun i j hle => eq i j (hle.trans
      ((mul_le_mul_of_nonneg_left (hsum n) (by norm_num)).trans (le_max_left _ _)))

end OAI.NumberTheory.Transcendence.MumfordTate.H.CI.Ex
