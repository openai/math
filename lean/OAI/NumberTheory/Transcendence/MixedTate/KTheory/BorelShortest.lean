module

public import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Group.Units

/-! # Shortest frame reduction

Reduction theory for GL over a totally imaginary number field. We give an elementary
construction of a well-reduced frame of vectors of integers, by minimizing total
squared length. Three uniform bounds:

* bounded index (`index_bound`): the inverse of the integral transition matrix has
  bounded denominator,
* well-conditioned after column scaling (`condition_bound`), even acting on all
  archimedean coordinates simultaneously,
* angles (`angle_bound`): two columns have inner product of size embedded-place-wise at
  most a constant times the **smaller** squared length.

We don't require a basis of the lattice. This avoids ideal class issues, and permits
simpler reduction arguments.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory.Borel.Reduction

open Matrix
open scoped Matrix.Norms.Operator


variable {n S : Type} [Fintype n] [Nonempty n] [DecidableEq n]
  [Fintype S] [Nonempty S]

abbrev R (S : Type) := S → ℂ
abbrev A (n S : Type) := Matrix n n (R S)
abbrev G (n S : Type) [Fintype n] [DecidableEq n] := (A n S)ˣ

variable {O : Subring (R S)}

/-- Properties of our lattice subring. -/
structure Good (O : Subring (R S)) : Prop where
  finite (B : ℝ) : {x | x ∈ O ∧ ‖x‖ ≤ B}.Finite
  cover : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ∃ y ∈ O, ‖x - y‖ ≤ B
  unit : ∀ x ∈ O, x ≠ 0 → IsUnit x

omit [Nonempty n] [Nonempty S] in
lemma row_bound (a : A n S) {B : ℝ} (hB : 0 ≤ B) :
    ‖a‖ ≤ B ↔ ∀ i, (∑ j, ‖a i j‖) ≤ B := by
  rw [Matrix.linfty_opNorm_def]
  let b : NNReal := ⟨B, hB⟩
  rw [show B = (b : ℝ) from rfl, NNReal.coe_le_coe, Finset.sup_le_iff]
  simp only [Finset.mem_univ, forall_true_left, ← NNReal.coe_le_coe, NNReal.coe_sum, coe_nnnorm]

omit [Nonempty n] [Nonempty S] in
lemma entry_le (a : A n S) (i j) : ‖a i j‖ ≤ ‖a‖ :=
  (Finset.single_le_sum (f := fun k ↦ ‖a i k‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)).trans
    ((row_bound _ (norm_nonneg _)).mp le_rfl i)

omit [Nonempty S] in
lemma bound_entry (a : A n S) (B : ℝ) (h : ∀ i j, ‖a i j‖ ≤ B) :
    ‖a‖ ≤ Fintype.card n * B := by
  inhabit n
  have : 0 ≤ B := (norm_nonneg _).trans (h default default)
  rw [row_bound _ (by positivity)]
  intro i
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ h i j)

omit [Nonempty n] [Nonempty S] in
lemma Good.finite_mat (h : Good O) (B : ℝ) :
    {a : A n S | a ∈ O.matrix ∧ ‖a‖ ≤ B}.Finite := by
  apply ((Set.Finite.pi' fun _ : n ↦ Set.Finite.pi' fun _ : n ↦ h.finite B).image Matrix.of).subset
  rintro a ⟨ha,hb⟩
  exact ⟨a, fun i j ↦ ⟨ha i j, (entry_le a i j).trans hb⟩, rfl⟩

omit [Nonempty S] in
lemma Good.approx (h : Good O) (n : Type) [Fintype n] (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ x : n → R S, ∃ r : ℕ, 0 < r ∧ r ≤ N ∧
      ∃ y, (∀ i, y i ∈ O) ∧ (∀ i, x i = 0 → y i = 0) ∧ ‖r • x - y‖ ≤ ε := by
  obtain ⟨B, hB, cov⟩ := h.cover
  have cov' (a : R S) : ∃ b ∈ O, (a = 0 → b = 0) ∧ ‖a - b‖ ≤ B := by
    by_cases ha : a = 0
    · exact ⟨0, O.zero_mem, fun _ ↦ rfl, by simpa [ha]⟩
    obtain ⟨b, hb, lb⟩ := cov a
    exact ⟨b, hb, fun e ↦ (ha e).elim, lb⟩
  obtain ⟨t, _, ft, cover⟩ := (isCompact_closedBall (0 : n → R S) B).finite_cover_balls (half_pos he)
  let := ft.fintype
  let N := Fintype.card t
  refine ⟨N, fun x ↦ ?_⟩
  choose y hy sy ly using fun (j : Fin (N+1)) (i : n) ↦ cov' (j.val • x i)
  let e j := j.val • x - y j
  have ex (j) : ∃ a : t, dist (e j) a < ε / 2 := by
    have hmem : e j ∈ Metric.closedBall 0 B := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (pi_norm_le_iff_of_nonneg hB).mpr (ly j)
    obtain ⟨a, ha, hb⟩ := Set.mem_iUnion₂.mp (cover hmem)
    exact ⟨⟨a, ha⟩, hb⟩
  choose f lf using ex
  obtain ⟨j, k, hjk, heq⟩ : ∃ j k, j < k ∧ f j = f k := by
    obtain ⟨j,k,hne,hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp [N])
    rcases hne.lt_or_gt with l | l
    · exact ⟨_,_,l,hf⟩
    · exact ⟨_,_,l,hf.symm⟩
  refine ⟨k.val - j.val, by omega, by omega, y k - y j,
    fun i ↦ O.sub_mem (hy k i) (hy j i), fun i h0 ↦ ?_, ?_⟩
  · rw [Pi.sub_apply, sy k i (by rw [h0, smul_zero]), sy j i (by rw [h0, smul_zero]), sub_self]
  rw [sub_nsmul x (by omega), ← sub_eq_add_neg, sub_sub_sub_comm, ← dist_eq_norm]
  calc
      dist (e k) (e j) ≤ dist (e k) (f k) + dist (e j) (f k) := dist_triangle_right _ _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add (lf k).le (heq ▸ (lf j).le)
      _ = _ := add_halves _

lemma max_coord {E : Type*} [SeminormedAddCommGroup E] (x : S → E) :
    ∃ i, ‖x i‖ = ‖x‖ := by
  obtain ⟨i,h⟩ := Finite.exists_max (fun i ↦ ‖x i‖)
  exact ⟨i, (norm_le_pi_norm _ _).antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr h)⟩

def energy (v : n → R S) : ℝ :=
  ∑ i, ∑ s, ‖v i s‖ ^ 2

omit [DecidableEq n] in
lemma energy_lower (v : n → R S) : ‖v‖ ^ 2 ≤ energy v := by
  obtain ⟨i, hi⟩ := max_coord v
  obtain ⟨s, hs⟩ := max_coord (v i)
  rw [← hi, ← hs]
  unfold energy
  refine le_trans ?_ (Finset.single_le_sum (f := fun i ↦ ∑ s, ‖v i s‖ ^ 2)
    (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)) (Finset.mem_univ i))
  exact Finset.single_le_sum (f := fun s ↦ ‖v i s‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ s)

def distortion (n S : Type) [Fintype n] [Fintype S] : ℝ :=
  Real.sqrt (Fintype.card n * (Fintype.card S : ℝ))

omit [DecidableEq n] in
lemma distortion_one : 1 ≤ distortion n S := by
  rw [distortion, Real.one_le_sqrt]
  exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast Fintype.card_pos)
    (by exact_mod_cast Fintype.card_pos)

omit [DecidableEq n] in
lemma distortion_pos : 0 < distortion n S := zero_lt_one.trans_le distortion_one

omit [Nonempty n] [DecidableEq n] [Nonempty S] in
lemma energy_upper (v : n → R S) : energy v ≤ (distortion n S * ‖v‖) ^ 2 := by
  rw [mul_pow, distortion, Real.sq_sqrt (by positivity), mul_assoc]
  have h (i s) : ‖v i s‖ ^ 2 ≤ ‖v‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm _ _).trans (norm_le_pi_norm _ _)) _
  simpa [energy] using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦
    Finset.sum_le_sum (s := Finset.univ) (fun s _ ↦ h i s))

omit [Nonempty n] [DecidableEq n] [Fintype S] [Nonempty S] in
lemma col_mul (a b : A n S) (j) : (a*b).col j = a *ᵥ b.col j := rfl

omit [Nonempty n] [Fintype S] in
lemma col_ne (g : G n S) (j) : g.val.col j ≠ 0 := by
  intro h
  have hz := col_mul (g⁻¹.val) g.val j
  rw [h, mulVec_zero, Units.inv_mul] at hz
  simpa using congrFun hz j

def cost (a : A n S) : ℝ := ∑ j, energy (a.col j)

lemma cost_bounds (a : A n S) (B : ℝ) (h : cost a ≤ B) :
    ‖a‖ ≤ Fintype.card n * Real.sqrt B := by
  refine bound_entry _ _ fun i j ↦ (norm_le_pi_norm (a.col j) i).trans (Real.le_sqrt_of_sq_le ?_)
  exact (energy_lower _).trans ((Finset.single_le_sum (f := fun j ↦ energy (a.col j))
    (fun _ _ ↦ (sq_nonneg _).trans (energy_lower _)) (Finset.mem_univ j)).trans h)

lemma exists_min (g : G n S) (hO : Good O) :
    ∃ t : G n S, t.val ∈ O.matrix ∧ ∀ a : A n S,
      IsUnit a → a ∈ O.matrix → cost (g.val*t.val) ≤ cost (g.val*a) := by
  let f (a) := cost (g.val*a)
  let s := {a : A n S | IsUnit a ∧ a ∈ O.matrix ∧ f a ≤ f 1}
  have sf : s.Finite := by
    apply (hO.finite_mat (‖g⁻¹.val‖ * (Fintype.card n * Real.sqrt (f 1)))).subset
    rintro a ⟨-, ha, h⟩
    refine ⟨ha, ?_⟩
    calc
      ‖a‖ = ‖g⁻¹.val * (g.val * a)‖ := by simp
      _ ≤ _ := (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left (cost_bounds _ _ h) (norm_nonneg _))
  obtain ⟨a, ⟨u, ha, la⟩, hmin⟩ := Set.exists_min_image s f sf ⟨1, isUnit_one, O.matrix.one_mem, le_rfl⟩
  refine ⟨u.unit, ha, fun b ub hb ↦ ?_⟩
  rcases le_total (f b) (f 1) with l|l
  · exact hmin b ⟨ub,hb,l⟩
  · exact la.trans l

omit [Nonempty n] [Fintype S] [Nonempty S] in
lemma det_mem {a : A n S} (h : a ∈ O.matrix) : a.det ∈ O := by
  let b : Matrix n n O := of fun i j ↦ ⟨a i j, h i j⟩
  rw [← (show O.subtype b.det = a.det from O.subtype.map_det b)]
  exact b.det.property

structure Short (O : Subring (R S)) (b t : G n S) : Prop where
  int : t.val ∈ O.matrix
  min (x : n → R S) (i) : (∀ j, (t.val *ᵥ x) j ∈ O) → x i ≠ 0 →
    energy (b.val.col i) ≤ energy (b.val *ᵥ x)

/-- Minimize total cost over integral frames, then try replacing a single column. -/
lemma short_exists (hO : Good O) (g : G n S) : ∃ t : G n S, Short O (g*t) t := by
  obtain ⟨t,ht,hmin⟩ := exists_min g hO
  refine ⟨t, ht, fun x j hx hj ↦ ?_⟩
  let a := t.val.updateCol j (t.val *ᵥ x)
  have ha : a ∈ O.matrix := by
    intro i k
    unfold a
    rw [updateCol_apply]
    split
    · exact hx i
    · exact ht i k
  have det : a.det = x j * t.val.det := by
    have heq : t.val *ᵥ x = fun i ↦ ∑ k, x k • t.val i k :=
      funext fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    unfold a
    rw [heq]
    exact t.val.det_updateCol_sum j x
  have ua : IsUnit a := by
    refine a.isUnit_iff_isUnit_det.mpr (hO.unit _ (det_mem ha) ?_)
    rw [det]
    have u := t.val.isUnit_iff_isUnit_det.mp t.isUnit
    exact fun e ↦ hj (u.mul_left_eq_zero.mp e)
  by_contra! lt
  let f (k) := energy ((g.val * a).col k)
  let z (k) := energy ((g.val * t.val).col k)
  have lj : f j < z j := by
    have : a.col j = t.val *ᵥ x := funext fun i ↦ by simp [a]
    dsimp only [f,z]
    rw [col_mul, this, mulVec_mulVec]
    exact lt
  refine (hmin a ua ha).not_gt (Finset.sum_lt_sum (f := f) (g := z) ?_ ⟨j, Finset.mem_univ j, lj⟩)
  intro k _
  obtain rfl|hne := eq_or_ne k j
  · exact lj.le
  have : a.col k = t.val.col k := funext fun i ↦ by simp [a, hne]
  simp only [f, z, col_mul, this, le_refl]

variable {b t : G n S}

omit [Nonempty n] [Nonempty S] in
lemma Short.vec_mem (h : Short O b t) {y : n → R S} (hy : ∀ j, y j ∈ O) (i) :
    (t.val *ᵥ y) i ∈ O :=
  O.sum_mem (fun j _ ↦ O.mul_mem (h.int i j) (hy j))

lemma Short.le (h : Short O b t) {x : n → R S} (hx : ∀ j, (t.val *ᵥ x) j ∈ O)
    {i} (hi : x i ≠ 0) :
    ‖b.val.col i‖ ≤ distortion n S * ‖b.val *ᵥ x‖ := by
  exact le_of_sq_le_sq ((energy_lower _).trans ((h.min x i hx hi).trans (energy_upper _)))
    (mul_nonneg distortion_pos.le (norm_nonneg _))

lemma exists_small_error (n S : Type) [Fintype n] [Nonempty n] [DecidableEq n]
    [Fintype S] [Nonempty S] :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ (b : G n S) (e : n → R S) (i : n), ‖e‖ ≤ ε →
      (∀ j, e j ≠ 0 → ‖b.val.col j‖ ≤ ‖b.val.col i‖) →
      distortion n S * ‖b.val *ᵥ e‖ ≤ ‖b.val.col i‖ / 2 := by
  let d := distortion n S
  let N := (Fintype.card n : ℝ)
  have hd : 0 < d := distortion_pos
  have hN : 1 ≤ N := by unfold N; exact_mod_cast Fintype.card_pos
  have pN : 0 < N := zero_lt_one.trans_le hN
  let ε := (d*N*2)⁻¹
  have p : 0 < ε := by unfold ε; positivity
  refine ⟨ε, p, inv_lt_one_of_one_lt₀ ?_, fun b e i he h ↦ ?_⟩
  · have : 1 ≤ d*N := one_le_mul_of_one_le_of_one_le distortion_one hN
    linarith
  have l (k j) : ‖b.val k j * e j‖ ≤ ‖b.val.col i‖ * ε := by
    by_cases hj : e j = 0
    · rw [hj, mul_zero, norm_zero]
      positivity
    exact (norm_mul_le _ _).trans
      (mul_le_mul ((norm_le_pi_norm (b.val.col j) k).trans (h _ hj))
        ((norm_le_pi_norm _ _).trans he) (norm_nonneg _) (norm_nonneg _))
  have l' : ‖b.val *ᵥ e‖ ≤ N * (‖b.val.col i‖ * ε) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun k ↦ ?_)
    simpa [N] using! norm_sum_le_of_le Finset.univ (fun j _ ↦ l k j)
  calc
    _ ≤ d * (N * (‖b.val.col i‖ * ε)) := mul_le_mul_of_nonneg_left l' hd.le
    _ = _ := by unfold ε; field_simp

variable (n) in
theorem index_bound (hO : Good O) :
    ∃ M : ℕ, 0 < M ∧ ∀ b t : G n S, Short O b t → M • t⁻¹.val ∈ O.matrix := by
  obtain ⟨ε, hε, _, err⟩ := exists_small_error n S
  obtain ⟨N,approx⟩ := hO.approx n ε hε
  refine ⟨N.factorial, Nat.factorial_pos _, fun b t h k j ↦ ?_⟩
  let x := t⁻¹.val.col j
  obtain ⟨r, rpos, rb, y, hy, _, he⟩ := approx x
  let e := r • x - y
  have et (k) : (t.val *ᵥ e) k ∈ O := by
    unfold e x
    rw [mulVec_sub, mulVec_smul, ← col_mul, Units.mul_inv, Pi.sub_apply, Pi.smul_apply]
    exact O.sub_mem (O.nsmul_mem (O.matrix.one_mem k j) r) (h.vec_mem hy k)
  have eq : r • x k = y k := by
    by_contra ne
    obtain ⟨i,hi,hmax⟩ := Set.exists_max_image {i | e i ≠ 0} (fun i ↦ ‖b.val.col i‖)
      (Set.toFinite _) ⟨k, sub_ne_zero.mpr ne⟩
    exact (half_lt_self (norm_pos_iff.mpr (col_ne b i))).not_ge
      ((h.le et hi).trans (err b e i he hmax))
  change N.factorial • x k ∈ O
  obtain ⟨s,hs⟩ := Nat.dvd_factorial rpos rb
  rw [hs, mul_comm, mul_smul, eq]
  exact O.nsmul_mem (hy k) _

variable (n) in
/-- First bound a coefficient of the longest relevant column. -/
private lemma condition_last (hO : Good O) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b t : G n S, Short O b t →
      ∀ x : n → R S, ∀ i, (∀ j, x j ≠ 0 → ‖b.val.col j‖ ≤ ‖b.val.col i‖) →
        ‖b.val.col i‖ * ‖x i‖ ≤ C * ‖b.val *ᵥ x‖ := by
  obtain ⟨ε, hε, lt, err⟩ := exists_small_error n S
  obtain ⟨N,approx⟩ := hO.approx n ε hε
  let d := distortion n S
  have hd : 0 < d := distortion_pos
  refine ⟨2*d*N, by positivity, fun b t h x i hx ↦ ?_⟩
  by_cases h0 : x i = 0
  · rw [h0, norm_zero, mul_zero]; positivity
  have p := norm_pos_iff.mpr h0
  let z := ‖x i‖⁻¹ • x
  have zi : ‖z i‖ = 1 := by
    rw [show z i = ‖x i‖⁻¹ • x i from rfl, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ p.ne']
  obtain ⟨r, rpos, rb, y, hy, sy, he⟩ := approx z
  have yi : y i ≠ 0 := by
    intro eq
    have l := (norm_le_pi_norm _ i).trans_lt (he.trans_lt lt)
    rw [Pi.sub_apply, eq, sub_zero, Pi.smul_apply, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast, zi, mul_one] at l
    exact l.not_ge (by exact_mod_cast rpos)
  let e := r • z - y
  have herr : d * ‖b.val *ᵥ e‖ ≤ ‖b.val.col i‖ / 2 := by
    refine err b e i he (fun j hj ↦ hx j (fun h0 ↦ hj ?_))
    have : z j = 0 := by simp [z, h0]
    simp [e, sy j this, this]
  have l : ‖b.val.col i‖ ≤ d * (N * ‖b.val *ᵥ z‖ + ‖b.val *ᵥ e‖) := by
    refine (h.le (h.vec_mem hy) yi).trans (mul_le_mul_of_nonneg_left ?_ hd.le)
    rw [show y = r • z - e by simp [e], mulVec_sub, mulVec_smul]
    apply (norm_sub_le _ _).trans
    rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast]
    gcongr
  have l' : ‖b.val.col i‖ ≤ 2*d*N * ‖b.val *ᵥ z‖ := by linarith only [herr,l]
  refine (mul_le_mul_of_nonneg_right l' p.le).trans_eq ?_
  unfold z
  rw [mulVec_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp

omit [Nonempty n] [Fintype S] [Nonempty S] in
lemma vec_single (a : A n S) (i) (r) :
    a *ᵥ Pi.single i r = r • a.col i := by
  funext j
  simp [mul_comm]

variable (n) in
theorem condition_bound (hO : Good O) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b t : G n S, Short O b t → ∀ x i,
      ‖b.val.col i‖ * ‖x i‖ ≤ C * ‖b.val *ᵥ x‖ := by
  obtain ⟨D, hD, last⟩ := condition_last n hO
  refine ⟨(1+D) ^ (Fintype.card n), by positivity, fun b t h x j ↦ ?_⟩
  rw [← Finset.card_univ]
  suffices ∀ s : Finset n, ∀ x' : n → R S, (∀ i, x' i ≠ 0 → i ∈ s) →
      ‖b.val.col j‖ * ‖x' j‖ ≤ (1+D) ^ s.card * ‖b.val *ᵥ x'‖ from
    this _ x (fun _ _ ↦ Finset.mem_univ _)
  clear x
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro x hx
    by_cases h0 : x j = 0
    · rw [h0, norm_zero, mul_zero]; positivity
    obtain ⟨i, hi, mx⟩ := s.exists_max_image (fun i ↦ ‖b.val.col i‖) ⟨j, hx j h0⟩
    have l := last b t h x i (fun k ne ↦ mx k (hx k ne))
    obtain rfl|hne := eq_or_ne j i
    · refine l.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact (show D ≤ 1 + D by linarith).trans
        (le_self_pow₀ (by linarith) (Finset.card_pos.mpr ⟨_,hi⟩).ne')
    let y := x - Pi.single i (x i)
    have hy (k) (hk : y k ≠ 0) : k ∈ s.erase i := by
      obtain rfl|ne := eq_or_ne k i
      · simp [y] at hk
      · exact Finset.mem_erase.mpr ⟨ne, hx k (by simpa [y, ne] using hk)⟩
    have ih' := ih _ (Finset.erase_ssubset hi) y hy
    rw [show y j = x j by simp [y, hne]] at ih'
    apply ih'.trans
    rw [← Finset.card_erase_add_one hi, pow_succ, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold y
    rw [mulVec_sub, vec_single, add_mul, one_mul]
    apply (norm_sub_le _ _).trans
    rw [mul_comm] at l
    exact add_le_add le_rfl ((norm_smul_le _ _).trans l)

open scoped ComplexConjugate

def dot (r z : R S) : ℝ := ∑ s, (conj (r s) * z s).re

lemma dot_self (z : R S) : ‖z‖ ^ 2 ≤ dot z z := by
  have eq : dot z z = ∑ s, ‖z s‖ ^ 2 := Finset.sum_congr rfl fun s _ ↦ by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  obtain ⟨s,hs⟩ := max_coord z
  rw [eq, ← hs]
  exact Finset.single_le_sum (f := fun s ↦ ‖z s‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ s)

omit [Nonempty S] in
lemma dot_upper (r z : R S) : dot r z ≤ Fintype.card S * (‖r‖ * ‖z‖) := by
  have l (s) : (conj (r s) * z s).re ≤ ‖r‖ * ‖z‖ := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (norm_le_pi_norm _ _) (norm_le_pi_norm _ _) (norm_nonneg _) (norm_nonneg _)
  simpa [dot] using Finset.sum_le_sum (s := Finset.univ) (fun s _ ↦ l s)

omit [Nonempty S] in
lemma dot_err (c : ℝ) (r z : R S) :
    dot (c • z - r) z = c * dot z z - dot r z := by
  simp [dot, Finset.sum_sub_distrib, sub_mul, mul_assoc, Finset.mul_sum]

lemma Good.probe (hO : Good O) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z : R S, z ≠ 0 → ∃ r ∈ O, r ≠ 1 ∧ ‖r‖ ≤ L ∧ ‖z‖ ≤ dot r z := by
  obtain ⟨B,hB,cov⟩ := hO.cover
  let D := Fintype.card S * B + (B + 2)
  have pD : 0 < D := by unfold D; positivity
  refine ⟨D+B, by positivity, fun z hz ↦ ?_⟩
  have pz := norm_pos_iff.mpr hz
  let c := D / ‖z‖
  have pc : 0 < c := by unfold c; positivity
  obtain ⟨r,hr,e⟩ := cov (c • z)
  have eq : c * ‖z‖ = D := div_mul_cancel₀ _ pz.ne'
  have norm : ‖c • z‖ = D := by rw [norm_smul, Real.norm_of_nonneg pc.le, eq]
  have ineq := abs_le.mp ((abs_norm_sub_norm_le _ _).trans e)
  rw [norm] at ineq
  refine ⟨r,hr,?_, by linarith only [ineq], ?_⟩
  · rintro rfl
    rw [norm_one] at ineq
    have : B+2 ≤ D := le_add_of_nonneg_left (by positivity)
    linarith only [ineq,this]
  have l := (dot_upper (c • z - r) z).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e pz.le) (by positivity))
  rw [dot_err] at l
  have l' := mul_le_mul_of_nonneg_left (dot_self z) pc.le
  rw [sq, ← mul_assoc, eq] at l'
  unfold D at l'
  linarith only [l,l',pz,mul_nonneg hB pz.le]

omit [Nonempty n] [DecidableEq n] [Nonempty S] in
lemma energy_sub (a : A n S) (i j) (r : R S) :
    energy (a.col j - r • a.col i) =
      energy (a.col j) + energy (r • a.col i) -
      2 * dot r ((star a * a) i j) := by
  unfold energy dot
  rw [mul_apply]
  simp only [Finset.sum_apply, Finset.mul_sum, Complex.re_sum]
  rw [Finset.sum_comm (γ := S), ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simpa [Complex.normSq_eq_norm_sq, mul_assoc, mul_comm, mul_left_comm] using
    Complex.normSq_sub (a k j s) (r s * a k i s)

lemma Short.dot_bound (h : Short O b t) (i j) {r} (hr : r ∈ O) (ne : r ≠ 1) :
    dot r ((star b.val * b.val) i j) ≤ energy (r • b.val.col i) := by
  let x : n → R S := Pi.single j 1 - Pi.single i r
  have hx (k) : x k ∈ O := by
    apply O.sub_mem
    · rw [Pi.single_apply]
      split
      · exact O.one_mem
      · exact O.zero_mem
    · rw [Pi.single_apply]
      split
      · exact hr
      · exact O.zero_mem
  have xj : x j ≠ 0 := by
    obtain rfl|hn := eq_or_ne j i
    · simpa [x] using sub_ne_zero.mpr ne.symm
    simp [x,hn]
  have l := h.min x j (h.vec_mem hx) xj
  unfold x at l
  rw [mulVec_sub, vec_single, one_smul, vec_single, energy_sub] at l
  linarith only [l,(sq_nonneg _).trans (energy_lower (r • b.val.col i))]

variable (n) in
theorem angle_bound (hO : Good O) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b t : G n S, Short O b t → ∀ i j,
      ‖(star b.val * b.val) i j‖ ≤ C * ‖b.val.col i‖ ^ 2 := by
  obtain ⟨L, _, probe⟩ := hO.probe
  refine ⟨(distortion n S * L)^2, sq_nonneg _, fun b t h i j ↦ ?_⟩
  by_cases hz : (star b.val * b.val) i j = 0
  · rw [hz, norm_zero]; positivity
  obtain ⟨r,hr,ne,lr,l⟩ := probe _ hz
  apply ((l.trans (h.dot_bound i j hr ne)).trans (energy_upper _)).trans
  rw [← mul_pow, mul_assoc]
  exact pow_le_pow_left₀ (mul_nonneg distortion_pos.le (norm_nonneg _))
    (mul_le_mul_of_nonneg_left ((norm_smul_le _ _).trans
      (mul_le_mul_of_nonneg_right lr (norm_nonneg _))) distortion_pos.le) _

/-! ### Cover by thin patches

Given independent exponential scales `d` for the columns and a matrix `b`,
we track the column-normalized matrix `body d b = b D⁻¹` and also the
row-normalized Gram matrix `shape d b = D⁻² b* b`.
Our thin patches are where the latter is in a fixed compact subset of GL;
then the former also stays in a compact.
-/

@[ext]
structure Scale (n : Type) where
  e : n → ℕ
  low : ∃ i, e i = 0

def Scale.w (d : Scale n) (i : n) : ℝ := 4 ^ d.e i

def Scale.top (d : Scale n) : ℕ := Finset.univ.sup d.e

def Scale.height (d : Scale n) : ℝ := 4 ^ d.top

omit [Fintype n] [Nonempty n] [DecidableEq n] in
lemma Scale.one_le (d : Scale n) (i) : 1 ≤ d.w i := one_le_pow₀ (by norm_num)

omit [Fintype n] [Nonempty n] [DecidableEq n] in
lemma Scale.pos (d : Scale n) (i) : 0 < d.w i := zero_lt_one.trans_le (d.one_le i)

omit [Nonempty n] [DecidableEq n] in
lemma Scale.bound (d : Scale n) (i) : d.w i ≤ d.height :=
  pow_le_pow_right₀ (by norm_num) (Finset.le_sup (Finset.mem_univ i))

variable (S) in
def Scale.diag (d : Scale n) : G n S where
  val := diagonal fun i ↦ d.w i • 1
  inv := diagonal fun i ↦ (d.w i)⁻¹ • 1
  val_inv := by simp [smul_smul, fun i ↦ (d.pos i).ne']
  inv_val := by simp [smul_smul, fun i ↦ (d.pos i).ne']

namespace Scale

variable (d : Scale n)

omit [Fintype S] [Nonempty S] [Nonempty n] in
lemma diag_val : ((d.diag S) : G n S).val = diagonal fun i ↦ d.w i • 1 := rfl

omit [Fintype S] [Nonempty S] [Nonempty n] in
lemma diag_inv : ((d.diag S) : G n S)⁻¹.val = diagonal fun i ↦ (d.w i)⁻¹ • 1 := rfl

omit [Fintype S] [Nonempty S] [Nonempty n] in
lemma star_diag : star ((d.diag S) : G n S) = (d.diag S) := by
  apply Units.ext
  simp [diag_val, Matrix.star_eq_conjTranspose]

omit [Fintype S] [Nonempty S] [Nonempty n] in
lemma diag_mul (a : A n S) (i j) :
    ((d.diag S).val * a) i j = d.w i • a i j := by simp [diag_val]

omit [Fintype S] [Nonempty S] [Nonempty n] in
lemma inv_mul (a : A n S) (i j) :
    ((d.diag S)⁻¹.val * a) i j = (d.w i)⁻¹ • a i j := by rw [diag_inv]; simp

omit [Fintype S] [Nonempty S] [Nonempty n] in
lemma mul_diag (a : A n S) (i j) :
    (a * (d.diag S).val) i j = d.w j • a i j := by simp [diag_val]

omit [Fintype S] [Nonempty S] [Nonempty n] in
lemma mul_inv (a : A n S) (i j) :
    (a * (d.diag S)⁻¹.val) i j = (d.w j)⁻¹ • a i j := by rw [diag_inv]; simp

end Scale

def body (d : Scale n) (b : G n S) : G n S :=
  b * (d.diag S)⁻¹

def shape (d : Scale n) (b : G n S) : G n S :=
  (d.diag S)⁻¹ * ((d.diag S)⁻¹ * (star b * b))

omit [Fintype S] [Nonempty S] [Nonempty n] in
lemma shape_eq (d : Scale n) (b : G n S) :
    shape d b = (d.diag S)⁻¹ * (star (body d b) * body d b) * d.diag S := by
  simp [shape, body, d.star_diag, mul_assoc]

omit [Fintype S] [Nonempty S] [Nonempty n] in
lemma det_shape (d : Scale n) (b : G n S) :
    (shape d b).val.det = (star (body d b) * body d b).val.det := by
  rw [shape_eq, Units.val_mul, Units.val_mul, det_mul_comm, ← mul_assoc,
    Units.mul_inv, one_mul]

omit [Fintype S] [Nonempty S] [Nonempty n] in
lemma diag_shape (d : Scale n) (b : G n S) (i) :
    (shape d b).val i i = (star (body d b) * body d b).val i i := by
  rw [shape_eq, Units.val_mul, Units.val_mul, d.mul_diag, d.inv_mul,
    smul_inv_smul₀ (d.pos i).ne']

omit [Nonempty n] [Nonempty S] in
lemma compact_bound {K : Set (G n S)} (hK : IsCompact K) :
    ∃ B : ℝ, 0 < B ∧ ∀ g ∈ K, ‖g.val‖ ≤ B := by
  obtain ⟨B,h⟩ := hK.exists_bound_of_continuousOn Units.continuous_val.continuousOn
  exact ⟨max B 1, by positivity, fun g hg ↦ (h g hg).trans (le_max_left _ _)⟩

lemma bind_compact (n S : Type) [Fintype n] [DecidableEq n] [Fintype S] (B B' : ℝ) :
    ∃ K : Set (G n S), IsCompact K ∧ ∀ g : G n S, ‖g.val‖ ≤ B → ‖g⁻¹.val‖ ≤ B' → g ∈ K := by
  have h := (isCompact_closedBall (0 : A n S) B).prod
    ((isCompact_closedBall (0 : A n S) B').image MulOpposite.opHomeomorph.continuous)
  refine ⟨_, Topology.IsClosedEmbedding.isCompact_preimage _root_.Units.isClosedEmbedding_embedProduct h, fun g hg hi ↦ ?_⟩
  exact ⟨mem_closedBall_zero_iff.mpr hg, g⁻¹.val, mem_closedBall_zero_iff.mpr hi, rfl⟩

omit [Nonempty n] [Nonempty S] in
lemma det_compact {K : Set (G n S)} (hK : IsCompact K) (B : ℝ) (f : A n S → A n S)
    (hf : Continuous f) (test : ∀ a, IsUnit (f a) → IsUnit a) :
    ∃ L : Set (G n S), IsCompact L ∧ ∀ g : G n S, ‖g.val‖ ≤ B → ∀ k ∈ K,
      (f g.val).det = k.val.det → g ∈ L := by
  let M := Metric.closedBall 0 B ∩
    ((fun a ↦ (f a).det) ⁻¹' ((fun k : G n S ↦ k.val.det) '' K))
  have hM : IsCompact M := (isCompact_closedBall _ _).inter_right
    ((hK.image Units.continuous_val.matrix_det).isClosed.preimage hf.matrix_det)
  have inc : M ⊆ Set.range Units.val := by
    rintro a ⟨-, k,-,he⟩
    have : IsUnit a := by
      dsimp only at he
      apply test
      rw [isUnit_iff_isUnit_det, ← he]
      exact k.val.isUnit_iff_isUnit_det.mp k.isUnit
    exact ⟨this.unit,rfl⟩
  refine ⟨Units.val ⁻¹' M, ?_, fun g hg k hk he ↦
    ⟨mem_closedBall_zero_iff.mpr hg, k,hk,he.symm⟩⟩
  have e : Topology.IsEmbedding (Units.val : G n S → A n S) :=
    (Units.isOpenEmbedding_val (R := A n S)).isEmbedding
  rw [e.isCompact_iff,
    Set.image_preimage_eq_of_subset inc]
  exact hM

omit [Nonempty n] [DecidableEq n] in
lemma entry_sq (a : A n S) (i j) :
    ‖a i j‖ ^ 2 ≤ ‖(star a * a) j j‖ := by
  obtain ⟨s,hs⟩ := max_coord (a i j)
  rw [←hs]
  refine le_trans ?_ (norm_le_pi_norm _ s)
  refine le_trans ?_ (Complex.re_le_norm _)
  simp only [mul_apply, Finset.sum_apply, Pi.mul_apply, Complex.re_sum,
    star_apply, Pi.star_apply, RCLike.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.ofReal_re]
  exact Finset.single_le_sum (f := fun k ↦ ‖a k j s‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

lemma body_compact {K : Set (G n S)} (hK : IsCompact K) :
    ∃ L : Set (G n S), IsCompact L ∧ ∀ d b, shape d b ∈ K → body d b ∈ L := by
  obtain ⟨B,_,hk⟩ := compact_bound hK
  have test (a : A n S) (h : IsUnit (star a * a)) : IsUnit a := by
    rw [isUnit_iff_isUnit_det, det_mul, IsUnit.mul_iff] at h
    exact a.isUnit_iff_isUnit_det.mpr h.2
  obtain ⟨L, hL, inc⟩ := det_compact hK (Fintype.card n * Real.sqrt B) (fun a ↦ star a * a)
    (by fun_prop) test
  refine ⟨L, hL, fun d b hb ↦ inc _ (bound_entry _ _ fun i j ↦
    Real.le_sqrt_of_sq_le ((entry_sq _ _ _).trans ?_)) _ hb (det_shape d b).symm⟩
  have hj := (entry_le _ j j).trans (hk _ hb)
  rw [diag_shape] at hj
  exact hj

def four (k : ℤ) : ℝ := 4 ^ k

lemma four_pos (k) : 0 < four k := by unfold four; positivity

lemma four_add (k l) : four (k+l) = four k * four l := zpow_add₀ (by norm_num) _ _

lemma four_zero : four 0 = 1 := zpow_zero _

lemma four_neg (k) : four (-k) = (four k)⁻¹ := zpow_neg _ _

def stretch (k : ℤ) (b : G n S) : G n S where
  val := four k • b.val
  inv := (four k)⁻¹ • b⁻¹.val
  val_inv := by rw [smul_mul_assoc, mul_smul_comm, smul_inv_smul₀ (four_pos k).ne', Units.mul_inv]
  inv_val := by rw [smul_mul_assoc, mul_smul_comm, inv_smul_smul₀ (four_pos k).ne', Units.inv_mul]

omit [Nonempty n] [Fintype S] [Nonempty S] in
lemma stretch_val (k) (b : G n S) : (stretch k b).val = four k • b.val := rfl

omit [Nonempty n] [Fintype S] [Nonempty S] in
lemma stretch_zero (b : G n S) : stretch 0 b = b := Units.ext (by rw [stretch_val, four_zero, one_smul])

omit [Nonempty n] [Fintype S] [Nonempty S] in
lemma stretch_stretch (k l) (b : G n S) : stretch k (stretch l b) = stretch (k+l) b := by
  apply Units.ext; simp [stretch_val, four_add, mul_smul]

omit [Nonempty n] [Fintype S] [Nonempty S] in
lemma stretch_mul (k) (a b : G n S) : stretch k a * b = stretch k (a*b) :=
  Units.ext (smul_mul_assoc _ _ _)

omit [Nonempty n] [Fintype S] [Nonempty S] in
lemma mul_stretch (k) (a b : G n S) : a * stretch k b = stretch k (a*b) :=
  Units.ext (mul_smul_comm _ _ _)

omit [Nonempty n] [Fintype S] [Nonempty S] in
lemma stretch_inv (k) (b : G n S) : (stretch k b)⁻¹ = stretch (-k) b⁻¹ := by
  apply Units.ext; rw [stretch_val, four_neg]; rfl

def Frame (O : Subring (R S)) (M : ℕ) (v : G n S) : Prop :=
  ∃ k t, v = stretch k t ∧ t.val ∈ O.matrix ∧ M • t⁻¹.val ∈ O.matrix

lemma choose_scale (b : G n S) :
    ∃ k, ∃ d : Scale n, ∀ i, ‖b.val.col i‖ * (four k / d.w i) ∈ Set.Icc 1 4 := by
  obtain ⟨i,hi⟩ := Finite.exists_min (fun i ↦ ‖b.val.col i‖)
  obtain ⟨l,h1,h2⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr (col_ne b i))
    (show (1:ℝ) < 4 by norm_num)
  have lo (j) : 1 ≤ ‖b.val.col j‖ * four (-l) := by
    rw [four_neg, ← div_eq_mul_inv, one_le_div (four_pos l)]
    exact h1.trans (hi j)
  have up : ‖b.val.col i‖ * four (-l) < 4 := by
    rw [four_neg, ← div_eq_mul_inv, div_lt_iff₀ (four_pos l), mul_comm]
    rw [zpow_add_one₀ (by norm_num)] at h2
    exact h2
  choose e le gt using fun j ↦ exists_nat_pow_near (lo j) (show (1:ℝ) < 4 by norm_num)
  have zi : e i = 0 := by
    by_contra ne
    exact ((le i).trans_lt up).not_ge (le_self_pow₀ (by norm_num) ne)
  let d : Scale n := ⟨e,i,zi⟩
  refine ⟨-l,d,fun j ↦ ?_⟩
  rw [← mul_div_assoc, Set.mem_Icc, one_le_div (d.pos j), div_le_iff₀ (d.pos j)]
  exact ⟨le j, (gt j).le.trans_eq (pow_succ' _ _)⟩

omit [Fintype S] [Nonempty S] [Nonempty n] in
lemma shape_stretch (k) (b : G n S) (d : Scale n) (i j) :
    (shape d (stretch k b)).val i j =
      (four k / d.w i) ^ 2 • (star b.val * b.val) i j := by
  rw [shape, Units.val_mul, d.inv_mul, Units.val_mul, d.inv_mul, Units.val_mul, Units.coe_star,
    stretch_val, star_smul, star_trivial, smul_mul_assoc, mul_smul_comm, Matrix.smul_apply, Matrix.smul_apply]
  simp only [smul_smul]
  congr 1
  ring

omit [Fintype S] [Nonempty S] [Nonempty n] in
lemma body_stretch (k) (b : G n S) (d : Scale n) (i j) :
    (body d (stretch k b)).val i j = (four k / d.w j) • b.val i j := by
  rw [body, Units.val_mul, d.mul_inv, stretch_val, Matrix.smul_apply, smul_smul, mul_comm, div_eq_mul_inv]

omit [Fintype S] [Nonempty S] [Nonempty n] in
lemma body_stretch_inv (k) (b : G n S) (d : Scale n) (i j) :
    (body d (stretch k b))⁻¹.val i j = (four k / d.w i)⁻¹ • b⁻¹.val i j := by
  rw [body, _root_.mul_inv_rev, inv_inv, Units.val_mul, d.diag_mul, stretch_inv, stretch_val, four_neg,
    Matrix.smul_apply, smul_smul, inv_div, div_eq_mul_inv]

variable (n) in
/-- Every point belongs to a thin patch indexed by a scale and a frame;
uniform compact and uniform denominator. -/
theorem patch_cover (hO : Good O) :
    ∃ (M : ℕ) (K : Set (G n S)), 0 < M ∧ IsCompact K ∧
      ∀ g : G n S, ∃ v, Frame O M v ∧ ∃ d, shape d (g*v) ∈ K := by
  obtain ⟨M,hM,idx⟩ := index_bound n hO
  obtain ⟨C,hC,cond⟩ := condition_bound n hO
  obtain ⟨D,hD,angle⟩ := angle_bound n hO
  let N := (Fintype.card n : ℝ)
  obtain ⟨L,hL,iL⟩ := bind_compact n S (N*4) (N*C)
  have cp : Continuous (fun p : G n S ↦ star p * p) := by fun_prop
  obtain ⟨K,hK,iK⟩ := det_compact (hL.image cp) (N*(D*4^2)) id continuous_id (fun _ ↦ id)
  refine ⟨M,K,hM,hK,fun g ↦ ?_⟩
  obtain ⟨t,short⟩ := short_exists hO g
  let b := g*t
  obtain ⟨k,d,size⟩ := choose_scale b
  have pos (i) := div_pos (four_pos k) (d.pos i)
  refine ⟨stretch k t, ⟨k,t,rfl,short.int,idx _ _ short⟩, d, ?_⟩
  rw [mul_stretch]
  have P : body d (stretch k b) ∈ L := by
    refine iL _ (bound_entry _ _ fun i j ↦ ?_) (bound_entry _ _ fun i j ↦ ?_)
    · rw [body_stretch, norm_smul, Real.norm_of_nonneg (pos j).le, mul_comm]
      exact (mul_le_mul_of_nonneg_right (norm_le_pi_norm (b.val.col j) i) (pos j).le).trans
        (size j).2
    · rw [body_stretch_inv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pos i).le)]
      have hi : (four k / d.w i)⁻¹ ≤ ‖b.val.col i‖ := (inv_le_iff_one_le_mul₀ (pos i)).mpr (size i).1
      have c := cond b t short (b⁻¹.val.col j) i
      rw [← col_mul, Units.mul_inv] at c
      refine (mul_le_mul_of_nonneg_right hi (norm_nonneg _)).trans (c.trans ?_)
      refine mul_le_of_le_one_right hC ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ ?_)
      rw [col_apply, one_apply]
      split <;> simp
  change shape d (stretch k b) ∈ K
  refine iK _ (bound_entry _ _ fun i j ↦ ?_) _ (Set.mem_image_of_mem _ P) (det_shape _ _)
  rw [shape_stretch, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ (four k / d.w i)^2 * (D * ‖b.val.col i‖^2) :=
      mul_le_mul_of_nonneg_left (angle _ _ short i j) (sq_nonneg _)
    _ = D * (‖b.val.col i‖ * (four k / d.w i))^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (zero_le_one.trans (size i).1) (size i).2 _) hD

end OAI.NumberTheory.Transcendence.MixedTate.KTheory.Borel.Reduction
