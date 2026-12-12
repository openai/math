module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Approximation.ApproximationFamilies
public import OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap.Gap
import OAI.NumberTheory.Transcendence.PadicSchanuel.Approximation.PolydiscPeaks
import OAI.NumberTheory.Transcendence.PeriodRelations.Specialization.Polydisc.Slice
import OAI.NumberTheory.Transcendence.Curves.Taylor.RationalGrowth
import OAI.Analysis.GenericTuples
import OAI.Analysis.UltrametricPolynomial
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Polynomial lower bounds on p-adic and complex boxes

A lower bound for all low-complexity integer polynomials at a center gives a
uniform, degree-dependent lower bound for the p-adic sup norm in a small box,
in terms of the archimedean norm. Multiplicativity gives reduction to prime
polynomials. Eliminating one variable at a time by a resultant transfers a
hypothetical small norm through the determinant estimate.
-/

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Approximation

open OAI.NumberTheory.Transcendence.PeriodRelations Specialization.Polydisc MvPolynomial Filter Real
open Schanuel.PolynomialGap (Fits amp amp_lt amp_large amp_pos amp_nonneg amp_mul amp_mono)
variable {ι : Type} {p : ℕ} [Fact p.Prime]

@[expose] public def Gap (a : ι → ℂ_[p]) (d M : ℝ) : Prop :=
  ∀ ⦃P⦄, P ≠ 0 → Fits d P → exp (-M) ≤ ‖aeval a P‖

variable {a : ι → ℂ_[p]} {d M : ℝ}

public lemma Gap.reindex (h : Gap a d M) {κ : Type} {j : κ → ι} (hj : Function.Injective j) :
    Gap (a ∘ j) d M := by
  intro P ne f
  rw [← aeval_rename]
  refine h ((map_ne_zero_iff _ (rename_injective _ hj)).mpr ne)
    ⟨(Nat.cast_le.mpr (totalDegree_rename_le ..)).trans f.deg, fun i ↦ ?_⟩
  change ‖AddMonoidAlgebra.coeff (rename j P) i‖ ≤ exp d
  by_cases hi : i ∈ Set.range (Finsupp.mapDomain j)
  · obtain ⟨n,rfl⟩ := hi
    rw [coeff_rename_mapDomain j hj]
    exact f.coeff n
  rw [coeff_rename_eq_zero _ _ _ (fun n h ↦ (hi ⟨n,h⟩).elim), norm_zero]
  exact (exp_pos _).le

-- This is the p-adic norm bound for a nonzero integer.
public lemma inv_norm_int_le_padicNorm {z : ℤ} (h : z ≠ 0) :
    ‖z‖⁻¹ ≤ ‖(z : ℂ_[p])‖ := by
  rw [inv_le_comm₀ (norm_pos_iff.mpr h) (norm_pos_iff.mpr (by exact_mod_cast h)),
    ← map_intCast (algebraMap ℚ_[p] ℂ_[p]) z, norm_algebraMap',
    Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast h), Padic.valuation_intCast,
    zpow_neg, zpow_natCast, inv_inv]
  have h' : (p : ℤ) ^ padicValInt p z ≤ |z| :=
    Int.le_of_dvd (abs_pos.mpr h) ((dvd_abs _ _).mpr (padicValInt_dvd z))
  rw [Int.norm_eq_abs]
  exact_mod_cast h'

namespace Window
open IsUltrametricDist

/-! ## Estimate on resultant at p -/

section
open Polynomial

lemma taylor_rd {q : Polynomial ℂ_[p]} {b : ℕ} (hq : q.natDegree ≤ b) (z : ℂ_[p]) :
    Uni.rd (taylor z q) b = Uni.rd q b := by
  by_cases h0 : q.natDegree = 0
  · have hc := eq_C_of_natDegree_eq_zero h0
    have ht : taylor z q = q := by
      conv_lhs => rw [hc, taylor_C]
      exact hc.symm
    rw [ht]
  unfold Uni.rd
  have h : taylor z (derivative q) = derivative (taylor z q) := by
    simp [taylor_apply, derivative_comp]
  rw [← h]
  rcases hq.lt_or_eq with hd|rfl
  · rw [resultant_eq_zero_of_lt_lt, resultant_eq_zero_of_lt_lt] <;>
      simp only [natDegree_derivative, natDegree_taylor, hd] <;> omega
  · simpa only [natDegree_derivative, natDegree_taylor] using resultant_taylor q (derivative q) z

lemma det {n : ℕ} (N : Matrix (Fin n) (Fin n) ℂ_[p]) (c : Fin n → ℝ)
    (h : ∀ i j, ‖N i j‖ ≤ bit(c i)) :
    ‖N.det‖ ≤ bit(∑ i, c i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  apply norm_sum_le_of_forall_le_of_nonneg (bit_pos _).le
  intro σ _
  have v : ‖∏ i, N i (σ i)‖ ≤ bit(∑ i, c i) := bitprod fun i _ => h i (σ i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;> simpa [e] using v

lemma rd (q : Polynomial ℂ_[p]) (b : ℕ) (c : Fin (b+(b-1)) → ℝ)
    (h : ∀ i, ∀ j ≤ (i.1 + 1), ‖q.coeff j‖ ≤ bit(c i)) :
    ‖Uni.rd q b‖ ≤ bit(∑ i, c i) := by
  unfold Uni.rd resultant
  refine det _ c ?_
  intro i j
  induction j using Fin.addCases <;> simp [sylvester] <;> split
  · rw [coeff_derivative, ← Nat.cast_add_one, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_natCast_le_one _ _)).trans
      (h i _ (by omega))
  · simpa using (bit_pos _).le
  · exact h i _ (by omega)
  · simpa using (bit_pos _).le

open Curves.DiskEstimates in
lemma index {q : Polynomial ℂ_[p]} {b k : ℕ} {B W : ℝ}
    (hk : k ≤ b) (hw : 0 ≤ W) (hb : W * k ≤ B)
    (hu : ∀ t, ‖t‖ < 1 → ‖q.eval t‖ ≤ 1)
    (hs : ∀ t, ‖t‖ < bit(-W) → ‖q.eval t‖ ≤ bit(-(2*B))) :
    ‖Uni.rd q b‖ ≤ bit(-(B*k)) := by
  refine up (rd q b (fun i => if i.1 < k then -B else 0) ?_) ?_
  · intro i j hj
    split
    · have hj' : (j : ℝ) ≤ k := by exact_mod_cast (show j ≤ k by omega)
      have c := norm_coeff_mul_pow_le (ultra_averaging _) q (bit_pos _) hs j
      rw [bit_pow] at c
      rw [← mul_le_mul_iff_left₀ (bit_pos (-W * j)), ← bit_add]
      exact up c (by linarith [mul_le_mul_of_nonneg_left hj' hw])
    · simpa using norm_coeff_mul_pow_le (ultra_averaging _) q zero_lt_one hu j
  · rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then -B else 0),
      ← Finset.sum_filter]
    have : {i ∈ Finset.range (b+(b-1)) | i < k} = Finset.range k := by
      ext; simp; omega
    simp [this, mul_comm]

end

variable {P : MvPolynomial ι ℤ} {D W L A : ℝ}

def box (a : ι → ℂ_[p]) (W : ℝ) (x : ι → ℂ_[p]) :=
  ∀ i, ‖x i - a i‖ < bit(-W)

lemma selfBox : box a W a := fun i ↦ by simpa using bit_pos (-W)

/-- A polynomial attains norm at least `2 ^ L` on the open polydisc. -/
def HasEvaluationLowerBound (a : ι → ℂ_[p]) (W : ℝ) (P : MvPolynomial ι ℤ) (L : ℝ) :=
  ∃ x, box a W x ∧ bit(L) ≤ ‖aeval x P‖

lemma mono (h : HasEvaluationLowerBound a W P L) (u : A ≤ L) : HasEvaluationLowerBound a W P A := by
  obtain ⟨x,b,v⟩ := h
  exact ⟨x,b,(bit_mono u).trans v⟩

lemma mul {Q : MvPolynomial ι ℤ}
    (h : HasEvaluationLowerBound a W P L) (k : HasEvaluationLowerBound a W Q A) : HasEvaluationLowerBound a W (P*Q) (L+A) := by
  obtain ⟨x,b,v⟩ := h
  obtain ⟨y,c,u⟩ := k
  obtain ⟨z,e,g⟩ := merge P Q b c
  refine ⟨z,e,?_⟩
  rw [bit_add]
  exact (mul_le_mul v u (bit_pos _).le (norm_nonneg _)).trans g

lemma prod {J : Type} {P : J → MvPolynomial ι ℤ} {L : J → ℝ}
    (h : ∀ i, HasEvaluationLowerBound a W (P i) (L i)) (s : Finset J) :
    HasEvaluationLowerBound a W (∏ i ∈ s, P i) (∑ i ∈ s, L i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨a,selfBox, by simp⟩
  | @insert i _ hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact mul (h i) ih

/-! ## Main lower bound -/

/-- Every integral polynomial, nonzero of log-sup ≤ A on the complex unit box,
has a value in the p-adic box of radius 2^(-W) at least
2^(-(W/D)*(A + (1 + 2 n)*deg)), n the number of variables. -/
def HasTwoBoxLowerBounds (a : ι → ℂ_[p]) (W D : ℝ) :=
  ∀ ⦃P : MvPolynomial ι ℤ⦄, P ≠ 0 → ∀ ⦃A⦄, Small ic P A →
    HasEvaluationLowerBound a W P (-(W/D*(A + (1 + 2 * Nat.card ι)*P.totalDegree)))

lemma ofPrime [Finite ι] (hW : 1 ≤ W/D)
    (hp : ∀ ⦃P : MvPolynomial ι ℤ⦄, Prime P → 0 < P.totalDegree →
      ∀ ⦃A⦄, Small ic P A → HasEvaluationLowerBound a W P (-(W/D*(A + P.totalDegree)))) :
    HasTwoBoxLowerBounds a W D := by
  intro P ne A u
  obtain ⟨n,Q,rfl,nz,prime⟩ := factors P ne
  have inj : Function.Injective ic := FaithfulSMul.algebraMap_injective ℤ ℂ
  choose c hc using fun i ↦ exists_sharp inj (nz i) 0 0
  have factor i : HasEvaluationLowerBound a W (Q i) (-(W/D*(c i + (Q i).totalDegree))) := by
    have small : Small ic (Q i) (c i) := (hc i).bound
    rcases Nat.eq_zero_or_pos (Q i).totalDegree with z|pos
    · refine ⟨a,selfBox,?_⟩
      have eqn := totalDegree_eq_zero_iff_eq_C.mp z
      have ne : AddMonoidAlgebra.coeff (Q i) 0 ≠ 0 := fun e ↦ nz i (by rw [eqn, e, map_zero])
      rw [z,Nat.cast_zero,add_zero,eqn,aeval_C,eq_intCast,rpow_neg zero_lt_two.le]
      apply le_trans _ (inv_norm_int_le_padicNorm ne)
      apply (inv_le_inv₀ (bit_pos _) (norm_pos_iff.mpr ne)).mpr
      have ct := small.coeff 0
      rw [ic,Int.coe_castRingHom,Complex.norm_intCast,← Int.norm_eq_abs] at ct
      exact up ct (le_mul_of_one_le_left (small.small_int_nonneg (nz i)) hW)
    · exact hp (prime i pos) pos small
  refine mono (prod factor _) ?_
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, degree_prod Q nz,
    Nat.cast_sum]
  exact neg_le_neg (mul_le_mul_of_nonneg_left (by linarith only [sum_sharp Q hc u])
    (zero_le_one.trans hW))

public lemma norm_aeval_le_one (ha : ∀ i, ‖a i‖ ≤ 1) (Q : MvPolynomial ι ℤ) :
    ‖aeval a Q‖ ≤ 1 :=
  (OAI.Analysis.norm_aeval_le_one_and_norm_sub_aeval_le Q ha ha
    (le_refl (0 : ℝ)) (fun i => by simp)).1

/-- Many low rows of the Sylvester determinant are tiny. -/
lemma elim_upper {B : ℝ} {k : ℕ} (e : ι)
    (ha : ∀ i, ‖a i‖ ≤ 1) (hw : 0 ≤ W) (hk : k ≤ P.degreeOf e) (hb : W * k ≤ B)
    (h : ¬HasEvaluationLowerBound a W P (-(2*B))) (x : Rest e → ℂ_[p])
    (hx : box (a ∘ Subtype.val) W x) :
    ‖aeval x (elim e P)‖ ≤ bit(-(B*k)) := by
  have w : bit(-W) ≤ 1 := rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  change ‖eval₂Hom (algebraMap ℤ ℂ_[p]) x (elim e P)‖ ≤ _
  rw [elim, Uni.map_rd, eval_slice, ← taylor_rd (degree_fiber_axis ..) (a e)]
  apply index hk hw hb
  · intro t ht
    rw [Polynomial.taylor_eval, eval_fiber]
    apply norm_aeval_le_one
    refine excl_cases e ?_ ?_
    · rw [point_axis_eq]
      apply (norm_add_le_max ..).trans
      exact max_le ht.le (ha e)
    · intro i
      rw [point_axis_coe, ← sub_add_cancel (x i) (a i)]
      exact (norm_add_le_max ..).trans (max_le ((hx i).le.trans w) (ha i))
  · intro t ht
    rw [Polynomial.taylor_eval, eval_fiber]
    by_contra! fail
    apply h
    refine ⟨_, ?_, fail.le⟩
    refine excl_cases e ?_ ?_
    · simpa [point_axis_eq]
    · intro i; rw [point_axis_coe]; exact hx i

lemma elim_small (e : ι) (ha : 0 ≤ A) (h : Small ic P A) :
    Small ic (elim e P) (8*(P.degreeOf e)^2 + 2*(P.degreeOf e)*A) := by
  intro x hx
  rw [eval_elim]
  have b := h.axis e hx
  simp only [Pi.zero_apply, Polynomial.taylor_zero] at b
  exact Uni.bitrd0 _ ha b

-- Key induction step when degree + log-sup is large (and P is prime).
-- Otherwise low complexity is already within reach of Gap.
-- We may select k low rows (k of order degreeₑ/D², rounded up).
-- The k-fold gain compensates for resultant complexity;
-- this enables a contradiction using visibility in lower dimension,
-- where we assume a larger D.
lemma big (ha : ∀ i, ‖a i‖ ≤ 1) (hd : 1000 ≤ D) (hw : 0 < W)
    (hp : Prime P) (pos : 0 < P.totalDegree) (e : ι)
    (he : (P.totalDegree : ℝ) ≤ D * P.degreeOf e)
    (hn : (Nat.card (Rest e) : ℝ) ≤ D)
    (recStep : HasTwoBoxLowerBounds (a ∘ (Subtype.val : Rest e → ι)) W (D^20))
    (small : Small ic P A) (large : D^2 ≤ A + P.totalDegree) :
    HasEvaluationLowerBound a W P (-(W/D*(A + P.totalDegree))) := by
  have a0 := small.small_int_nonneg hp.ne_zero
  have b : 0 < P.degreeOf e := by scl only [pos,he,hd]
  have t := degreeOf_le_totalDegree P e
  let k := ⌈P.degreeOf e / D^2⌉₊
  let B := W/D*(A + P.totalDegree)/2
  rw [show W/D*(A + P.totalDegree) = 2*B by dsimp [B]; ring]
  by_contra h
  obtain ⟨x,hx,v⟩ := recStep (ne_elim e hp b.ne') (elim_small e a0 small)
  have bound : k ≤ P.degreeOf e := Nat.ceil_le.mpr (by scl only [hd])
  have cut : W * k ≤ B := by scl unfold [k,B] only [hw,t,a0,large,hd]
  have cmp := le_bit_iff.mp (v.trans (elim_upper e ha hw.le bound cut h x hx))
  apply (not_lt_of_ge cmp)
  rw [neg_lt_neg_iff]
  have wd : 0 ≤ W/D^20 := by scl only [hw,hd]
  have deg : ((elim e P).totalDegree : ℝ) ≤ 2*P.totalDegree^2 := by
    exact_mod_cast degree_elim e (p := P)
  calc
    _ ≤ W/D^20 * ((8*(P.degreeOf e)^2 + 2*(P.degreeOf e)*A) +
          (1+2*D)*(2*P.totalDegree^2)) := by gcongr
    _ < _ := by scl unfold [k,B] only [a0,b,he,t,pos,hd,hw]

-- The gap forces visibility, if the gap's complexity budget d
-- exceeds an explicit power of D and W is large enough.
lemma visible [Finite ι] {n : ℕ}
    (gap : Gap a d M) (ha : ∀ i, ‖a i‖ ≤ 1)
    (hn : Nat.card ι ≤ n) (hn' : (Nat.card ι : ℝ) ≤ D)
    (hd : 1000 ≤ D) (cost : extCost D n ≤ d)
    (m1 : 1 ≤ M) (room : 2*M*d ≤ W) : HasTwoBoxLowerBounds a W D := by
  induction n using Nat.strong_induction_on generalizing D ι with
  | h n ih =>
    have high := (ext_lb hd n).trans cost
    refine ofPrime (by scl only [room,m1,high,hd]) ?_
    intro P hp pos A small
    rcases le_total (D^2) (A + P.totalDegree) with large | little
    · obtain ⟨e,he⟩ := big_degree pos hn'
      have c := card_rest e
      have shorter : Nat.card (Rest e) < n := by omega
      have hn2 : (Nat.card (Rest e) : ℝ) ≤ D :=
        (Nat.cast_le.mpr (show Nat.card (Rest e) ≤ Nat.card ι by omega)).trans hn'
      apply big ha hd (by scl only [room,m1,high,hd]) hp pos e he hn2 _ small large
      exact ih _ shorter (gap.reindex Subtype.val_injective) (fun _ ↦ ha _) le_rfl
        (hn2.trans (by scl only [hd])) (by scl only [hd]) ((ext_step hd shorter).trans cost)
    · have a0 := small.small_int_nonneg hp.ne_zero
      have fit : Fits d P := by
        refine ⟨by scl only [little,a0,high,hd], fun j ↦ ?_⟩
        have c := small.coeff j
        rw [ic, Int.coe_castRingHom, Complex.norm_intCast, ← Int.norm_eq_abs] at c
        exact c.trans (by scl only [little,a0,high,hd])
      refine ⟨a,selfBox,le_trans ?_ (gap hp.ne_zero fit)⟩
      scl only [a0,pos,m1,high,room,hd]

/-! ## Passing to the two-box test -/

lemma ic_inj : Function.Injective ic := FaithfulSMul.algebraMap_injective ℤ ℂ

-- Large-box log sup in bits is at least radius in bits times degree:
-- take top coefficient on each ray. These bound the top homogeneous
-- part throughout the unit disk, where integrality takes over.
open Shared.LinearNormalization in
lemma outer_degree {b A : ℝ} (h : Bound ic P 0 b A) (ne : P ≠ 0) :
    b * P.totalDegree ≤ A := by
  classical
  have deg : (map ic P).totalDegree = P.totalDegree := by
    rw [totalDegree, support_map_of_injective P ic_inj]; rfl
  have comp (n) : homogeneousComponent n (map ic P) =
      map ic (homogeneousComponent n P) := by
    ext
    simp [coeff_map, coeff_homogeneousComponent, apply_ite ic]
  refine sub_nonneg.mp (Bound.small_int_nonneg ?_ (topComponent_ne_zero ne))
  intro v hv
  have vb (i) : ‖v i‖ ≤ 1 := by simpa using hv i
  have c := (h.on_ray vb).coeff P.totalDegree
  have ray_eq : ray ic 0 v P = line (map ic P) 0 v :=
    (ray_map ic (RingHom.id ℂ) 0 v P).symm
  have top := coeff_line_totalDegree (map ic P) (0 : ι → ℂ) v
  rw [deg, comp, eval_map] at top
  rw [ray_eq, top] at c
  exact c

open Metric
variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [Algebra ℚ K]
  [Fintype ι]

/-- A polynomial evaluation lower bound at a point persists at an algebraically
independent tuple in the same ball after allowing a strict loss for nonconstants. -/
lemma exists_algebraicIndependent_of_eval_lower_bound [Algebra ℤ K] {B r : ℝ} {c x : ι → K}
    (hx : x ∈ ball c r)
    (high : bit(B) ≤ ‖aeval x P‖)
    (le : L ≤ B) (strict : P.totalDegree ≠ 0 → L < B) :
    ∃ y ∈ ball c r, AlgebraicIndependent ℚ y ∧ log 2 * L ≤ log ‖aeval y P‖ := by
  have hd := OAI.Analysis.dense_algebraicIndependent ℚ K ι
  have get : ∃ y ∈ ball c r, AlgebraicIndependent ℚ y ∧ bit(L) ≤ ‖aeval y P‖ := by
    by_cases z : P.totalDegree = 0
    · obtain ⟨y,hy,i⟩ := hd.inter_open_nonempty _ isOpen_ball ⟨x,hx⟩
      refine ⟨y,hy,i,?_⟩
      rw [totalDegree_eq_zero_iff_eq_C.mp z,aeval_C] at high ⊢
      exact (bit_mono le).trans high
    have cont : Continuous (fun y : ι → K ↦ ‖aeval y P‖) := by
      simpa only [eval_map] using! (map (algebraMap ℤ K) P).continuous_eval.norm
    have op : IsOpen (ball c r ∩ {y | bit(L) < ‖aeval y P‖}) :=
      isOpen_ball.inter (isOpen_lt continuous_const cont)
    have large : bit(L) < bit(B) := rpow_lt_rpow_of_exponent_lt one_lt_two (strict z)
    obtain ⟨y,⟨hy,b⟩,i⟩ := hd.inter_open_nonempty _ op ⟨x,hx,large.trans_le high⟩
    exact ⟨y,hy,i,le_of_lt b⟩
  obtain ⟨y,hy,i,b⟩ := get
  refine ⟨y,hy,i,?_⟩
  rw [mul_comm, ← log_rpow zero_lt_two]
  exact log_le_log (bit_pos _) b

variable {m : ℕ} {a : Fin m → ℂ_[p]}

lemma test {r R ρ : ℝ} (h : HasTwoBoxLowerBounds a W D) (hw : 0 < W/D)
    (hr : bit(-W) < r)
    (big : bit(1 + 2*m) < R)
    (pos : 0 ≤ ρ) (loss : ρ * (W/D) ≤ 1/8) : Test a r R ρ := by
  intro P ne
  obtain ⟨A,u⟩ := exists_sharp ic_inj ne 0 (1 + 2*m)
  have large := outer_degree u.bound ne
  have small : Small ic P A := u.bound.sub (by positivity)
  have a0 := small.small_int_nonneg ne
  have apos (n : P.totalDegree ≠ 0) : 0 < A := lt_of_lt_of_le (by positivity) large
  obtain ⟨x,hx,v⟩ := h ne small
  rw [Nat.card_fin] at v
  have dx : dist x a ≤ bit(-W) :=
    (dist_pi_le_iff (bit_pos _).le).mpr fun i ↦ by rw [dist_eq_norm]; exact (hx i).le
  obtain ⟨s,hs,si,low⟩ := exists_algebraicIndependent_of_eval_lower_bound
    (L := -(W/D*(3*A))) (mem_ball.mpr (dx.trans_lt hr)) v
    (neg_le_neg (mul_le_mul_of_nonneg_left (by linarith) hw.le))
    (fun n ↦ neg_lt_neg (mul_lt_mul_of_pos_left (by linarith [apos n]) hw))
  obtain ⟨y,hy,high⟩ := u.attain
  have dy : dist y 0 ≤ bit(1 + 2*m) :=
    (dist_pi_le_iff (bit_pos _).le).mpr fun i ↦ by rw [dist_eq_norm]; exact hy i
  change bit(A) ≤ ‖aeval y P‖ at high
  obtain ⟨t,ht,ti,top⟩ := exists_algebraicIndependent_of_eval_lower_bound
    (L := A/2) (mem_ball.mpr (dy.trans_lt big)) high
    (by linarith) (fun n ↦ by linarith [apos n])
  refine ⟨s,hs,si,t,ht,ti,?_⟩
  calc
    0 ≤ (1/2 - ρ * (W/D) * 3) * (log 2 * A) :=
      mul_nonneg (by linarith) (mul_nonneg (log_nonneg one_lt_two.le) a0)
    _ = ρ * (log 2 * -(W/D*(3*A))) + log 2 * (A/2) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left low pos) top

open scoped Topology

/-- Test availability at scales with a gap. -/
public lemma eventually_test {s : ℝ} (s0 : 0 < s) (s1 : s < 1)
    (ha : ∀ i, ‖a i‖ ≤ 1) :
    ∃ R, 1 ≤ R ∧ ∀ᶠ ξ in 𝓝[>] (0 : ℝ), ∀ᶠ k in atTop,
      Gap a (amp k s) (amp k (1-s)) →
        Test a (exp (-amp k (1 + 4*ξ))) R (amp k (ξ - 1)) := by
  refine ⟨bit(1 + 2*m) + 1, le_add_of_nonneg_left (bit_pos _).le, ?_⟩
  have ev : ∀ᶠ ξ in 𝓝[>] (0 : ℝ), 8*ξ * (1000:ℝ)^(m+1) ≤ s :=
    (tendsto_nhdsWithin_of_tendsto_nhds ((tendsto_id.const_mul (8:ℝ)).mul_const _)).eventually
      (ge_mem_nhds (by simpa))
  filter_upwards [self_mem_nhdsWithin, ev] with ξ (ξpos : 0 < ξ) cost
  have pd : 0 < 8*ξ := by positivity
  filter_upwards [
    eventually_ge_atTop 1,
    amp_large 1000 _ pd,
    amp_large m _ pd,
    amp_large 1 (1-s) (by linarith),
    amp_lt 2 (1-s+s) (1+5*ξ) (by linarith),
    amp_lt 2 (1+4*ξ) (1+5*ξ) (by linarith),
    amp_lt 8 ((ξ-1) + (1+5*ξ)) (8*ξ) (by linarith)]
    with k hk d m' m1 room fits loss gap
  rw [← amp_mul hk, ← mul_assoc] at room
  have bound : extCost (amp k (8*ξ)) m ≤ amp k s := by
    rw [extCost, amp, ← rpow_mul (Nat.cast_nonneg k)]
    exact amp_mono hk cost
  refine test (visible gap ha (by simp) (by simpa) d bound m1 room.le)
    (div_pos (amp_pos hk) (amp_pos hk)) ?_ (lt_add_one _) amp_nonneg ?_
  · rw [rpow_def_of_pos zero_lt_two, exp_lt_exp, mul_neg, neg_lt_neg_iff]
    have v : 1/2 ≤ log 2 := by rw [one_div]; exact Arith.Dioph.le_log2
    exact lt_of_lt_of_le (by linarith only [fits]) (mul_le_mul_of_nonneg_right v amp_nonneg)
  · rw [← mul_div_assoc, amp_mul hk, div_le_iff₀ (amp_pos hk)]
    linarith only [loss]

end Window
end OAI.NumberTheory.Transcendence.PadicSchanuel.Approximation
