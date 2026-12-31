module

public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Integral interpolation of jets

Part of the Hermite lemma in period-transfer. Evaluating a jet at the next
point of a geometric progression in terms of preceding jets, integrally
after uniform rescaling. We use multiplicative displacements.

The linear algebra here stays over an integral domain; no need to pass
to a fraction field. The q-binomial integrality in this argument is
replaced by ordinary (zero-jet) interpolation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Hermite

open Polynomial Finset

variable {R : Type*} [CommRing R] {l d : ℕ}

lemma det_diag {I : Type*} [DecidableEq I] [Fintype I]
    (M : Matrix I I R) (r : I → ℕ)
    (h : ∀ i j, i ≠ j → r i ≤ r j → M i j = 0) :
    M.det = ∏ i, M i i := by
  rw [Matrix.det_apply, sum_eq_single_of_mem 1 (mem_univ _)]
  · simp
  intro σ _ hσ
  obtain ⟨j, ne⟩ : ∃ j, σ j ≠ j := by
    by_contra! hh
    exact hσ (Equiv.ext hh)
  obtain ⟨i, hi, le⟩ : ∃ i, σ i ≠ i ∧ r (σ i) ≤ r i := by
    by_contra! hh
    apply (Equiv.sum_comp σ r).not_gt
    refine sum_lt_sum (fun i _ => ?_) ⟨j, mem_univ _, hh j ne⟩
    by_cases e : σ i = i
    · exact le_of_eq (congrArg r e.symm)
    exact (hh i e).le
  rw [prod_eq_zero (f := fun i => M (σ i) i) (mem_univ i) (h _ _ hi le), smul_zero]

/-- Linear algebra to evaluate next batch of jets `L` in terms of first
jets `J`. Test on polynomials (columns of `B`) on which both are
divisible by some `e` and `J` is (after dividing also by `z`)
unimodular. -/
private lemma span_rows [IsDomain R] {I K : Type*} [DecidableEq I] [Fintype I]
    {J B G : Matrix I I R} {L : Matrix K I R} {z : R} {e : I → R}
    (hz : z ≠ 0) (he : ∀ i, e i ≠ 0) (hG : G.det = 1)
    (hJ : ∀ i j, (J * B) i j = z * e j * G i j)
    (hL : ∀ k j, e j ∣ (L * B) k j) :
    ∃ A : Matrix K I R, z • L = A * J := by
  choose w hw using hL
  let W := Matrix.of w
  refine ⟨W * G.adjugate, ?_⟩
  have j : J * B = z • (G * Matrix.diagonal e) := by
    ext i j
    rw [hJ, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul]
    ac_rfl
  have w' : L * B = W * Matrix.diagonal e := by
    ext k i
    rw [hw, Matrix.mul_diagonal, mul_comm]
    rfl
  have hb : B.det ≠ 0 := by
    have v := congrArg Matrix.det j
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_mul, hG, one_mul, Matrix.det_diagonal] at v
    apply right_ne_zero_of_mul (a := J.det)
    rw [v]
    exact mul_ne_zero (pow_ne_zero _ hz) (prod_ne_zero_iff.mpr fun i _ => he i)
  have h : z • L * B = W * G.adjugate * J * B := by
    rw [Matrix.smul_mul, Matrix.mul_assoc _ J, j, Matrix.mul_smul, Matrix.mul_assoc W,
      ← Matrix.mul_assoc G.adjugate, Matrix.adjugate_mul, hG, one_smul, Matrix.one_mul, w']
  replace h := congrArg (· * B.adjugate) h
  simp only [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one] at h
  rw [Matrix.mul_assoc]
  ext k i
  exact mul_left_cancel₀ hb (congrFun (congrFun h k) i)

/-- Nodes polynomial. Also used for determinant computations. -/
def rootsPoly (s : Finset ℕ) (f : ℕ → R) : R[X] :=
  ∏ i ∈ s, (X - C (f i))

namespace rootsPoly

variable (s : Finset ℕ) (f : ℕ → R)

lemma monic : (rootsPoly s f).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

lemma degree [Nontrivial R] : (rootsPoly s f).natDegree = #s := by
  rw [rootsPoly, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp

lemma eval_at (x) : (rootsPoly s f).eval x = ∏ i ∈ s, (x - f i) := by
  simp [rootsPoly, eval_prod]

lemma dvd {i} (hi : i ∈ s) : X - C (f i) ∣ rootsPoly s f :=
  dvd_prod_of_mem _ hi

lemma eval_node {i} (hi : i ∈ s) : (rootsPoly s f).eval (f i) = 0 := by
  obtain ⟨_, he⟩ := dvd s f hi
  rw [he, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]

end rootsPoly

/-- Zero-jet recursion applied to a Lagrange numerator. -/
private lemma value_dvd [Nontrivial R] (q : R) (P : R[X]) (i : ℕ)
    (hd : P.natDegree < l) (hv : ∀ j < l, j ≠ i → P.eval (q ^ j) = 0) :
    P.eval (q ^ i) ∣ P.eval (q ^ l) := by
  let F := rootsPoly (range l) (q ^ ·)
  have hf : F.natDegree = l := (rootsPoly.degree ..).trans (card_range _)
  have head : F.coeff l = 1 := hf ▸ (rootsPoly.monic ..).coeff_natDegree
  have h : ∑ j ∈ range (l + 1), F.coeff j * P.eval (q ^ j) = 0 := by
    simp_rw [eval_eq_sum_range' hd, mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun k hk => ?_
    simp_rw [mul_left_comm _ (P.coeff k), pow_right_comm q _ k]
    rw [← mul_sum, ← eval_eq_sum_range' (show F.natDegree < l + 1 by omega),
      rootsPoly.eval_node _ _ hk, mul_zero]
  rw [sum_range_succ, head, one_mul, add_comm, add_eq_zero_iff_eq_neg] at h
  rw [h, dvd_neg]
  refine dvd_sum fun j hj => dvd_mul_of_dvd_right ?_ _
  by_cases e : j = i
  · exact dvd_of_eq (by rw [e])
  rw [hv j (mem_range.mp hj) e]
  exact dvd_zero _

def jet (Z x : R) : R[X] →+* R[X] :=
  eval₂RingHom C (C x * (1 + C Z * X))

lemma jet_X (Z x : R) : jet Z x X = C x * (1 + C Z * X) := eval₂_X ..

lemma jet_C (Z x y : R) : jet Z x (C y) = C y := eval₂_C ..

private lemma jet_node (Z x : R) :
    jet Z x (X - C x) = C x * C Z * X := by
  rw [map_sub, jet_X, jet_C]
  ring

private lemma jet_roots (s : Finset ℕ) (f : ℕ → R) (Z x : R)
    (h : ∀ j ∈ s, x - f j ∣ Z) :
    ∃ G : R[X], jet Z x (rootsPoly s f) = C ((rootsPoly s f).eval x) * G ∧
      constantCoeff G = 1 := by
  choose! b hb using h
  refine ⟨∏ j ∈ s, (1 + C x * C (b j) * X), ?_, by simp⟩
  rw [rootsPoly.eval_at, rootsPoly, map_prod, map_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun j hj => ?_
  rw [map_sub, jet_X, jet_C, hb j hj, map_mul, map_sub]
  ring

variable {q Z : R}

/-- Integrality condition on the geometric progression for jet interpolation. -/
structure Geo (q Z : R) (l : ℕ) : Prop where
  nz : Z ≠ 0
  unit : IsUnit q
  inj : Function.Injective (q ^ · : ℕ → R)
  dvd : ∀ {i j : ℕ}, i ≤ l → j ≤ l → i ≠ j → q ^ i - q ^ j ∣ Z

/-- Single test column. Up to scalar this is a power of
an ordinary Lagrange polynomial, times a monomial at its knot,
as in the manuscript. We use unnormalized Lagrange polynomials
and record a common divisor `e` at this knot and the next knot. -/
private lemma test [IsDomain R] (h : Geo q Z l) (k : Fin l × Fin d) :
    ∃ (B : R[X]) (e : R) (g : Fin l × Fin d → R),
      B.natDegree < d * l ∧ e ≠ 0 ∧
      (∀ j : Fin l × Fin d, (jet Z (q ^ j.1.val) B).coeff j.2 = Z ^ d * e * g j) ∧
      g k = 1 ∧ (∀ j, j ≠ k → j.2 ≤ k.2 → g j = 0) ∧
      ∀ a, e ∣ (jet Z (q ^ l) B).coeff a := by
  obtain ⟨i, a⟩ := k
  let x := q ^ i.val
  let s := (range l).erase i.val
  let P := rootsPoly s (q ^ ·)
  have dP : P.natDegree + 1 = l := by
    rw [rootsPoly.degree, card_erase_add_one (mem_range.mpr i.isLt), card_range]
  have hP : P.eval x ≠ 0 := by
    rw [rootsPoly.eval_at]
    exact prod_ne_zero_iff.mpr fun _ hj =>
      sub_ne_zero.mpr (h.inj.ne (mem_erase.mp hj).1.symm)
  have hx : IsUnit x := h.unit.pow _
  obtain ⟨G, hG, one⟩ := jet_roots s (q ^ ·) Z x fun _ hj =>
    h.dvd i.isLt.le (mem_range.mp (mem_erase.mp hj).2).le (mem_erase.mp hj).1.symm
  let B := C (Z ^ (d - a.val)) * (X - C x) ^ a.val * P ^ d
  let e := x ^ a.val * (P.eval x) ^ d
  refine ⟨B, e, fun j => if j.1 = i then ((G ^ d) * X ^ a.val).coeff j.2 else 0,
    ?_, mul_ne_zero (pow_ne_zero _ hx.ne_zero) (pow_ne_zero _ hP), ?_, ?_, ?_, ?_⟩
  · have : B.natDegree ≤ a.val + d * P.natDegree := by
      apply natDegree_mul_le.trans
      rw [natDegree_pow]
      apply Nat.add_le_add_right
      apply natDegree_mul_le.trans
      rw [natDegree_C, zero_add, natDegree_pow, natDegree_X_sub_C, mul_one]
    have : d * P.natDegree + d = d * l := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, dP]
    omega
  · rintro ⟨j, b⟩
    dsimp only
    split
    next hji =>
      subst j
      have eq : jet Z x B = C (Z ^ d * e) * (G ^ d * X ^ a.val) := by
        unfold B e
        rw [map_mul, map_mul, map_pow _ (X - C x), map_pow _ P,
          jet_C, jet_node, hG]
        conv_rhs => rw [show Z ^ d = Z ^ (d - a.val) * Z ^ a.val by
          rw [← pow_add, Nat.sub_add_cancel a.isLt.le]]
        simp only [map_mul, map_pow, mul_pow]
        ring
      rw [eq, coeff_C_mul]
    next hji =>
      have : X ^ d ∣ jet Z (q ^ j.val) B := by
        have hj : X - C (q ^ j.val) ∣ P :=
          rootsPoly.dvd s (q ^ ·) (mem_erase.mpr ⟨Fin.val_ne_of_ne hji, mem_range.mpr j.isLt⟩)
        replace hj := map_dvd (jet Z (q ^ j.val)) hj
        rw [jet_node] at hj
        rw [map_mul, map_pow _ P]
        exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (dvd_of_mul_left_dvd hj) _) _
      obtain ⟨p, eq⟩ := this
      rw [eq, mul_zero, mul_comm, coeff_mul_X_pow', ite_eq_right b.isLt.not_ge]
  · dsimp only
    rw [ite_eq_left rfl, coeff_mul_X_pow', ite_eq_left le_rfl, Nat.sub_self, ← constantCoeff_apply,
      map_pow, one, one_pow]
  · rintro ⟨j, b⟩ ne le
    dsimp only at *
    split
    · rw [coeff_mul_X_pow', ite_eq_right]
      intro hab
      exact ne (Prod.ext (by assumption) (le.antisymm hab))
    · rfl
  · intro b
    have hd : P.eval x ∣ P.eval (q ^ l) :=
      value_dvd q P i (by omega) fun _ hj ne =>
        rootsPoly.eval_node s _ (mem_erase.mpr ⟨ne, mem_range.mpr hj⟩)
    obtain ⟨Gl, hl, _⟩ := jet_roots s (q ^ ·) Z (q ^ l) fun _ hj =>
      let hlt := mem_range.mp (mem_erase.mp hj).2
      h.dvd le_rfl hlt.le hlt.ne'
    have : C ((P.eval (q ^ l)) ^ d) ∣ jet Z (q ^ l) B := by
      unfold B
      rw [map_pow, map_mul, map_pow _ P, hl, mul_pow]
      exact dvd_mul_of_dvd_right (dvd_mul_right ..) _
    obtain ⟨_, eq⟩ := this
    rw [eq, coeff_C_mul]
    refine dvd_mul_of_dvd_left ?_ _
    simpa only [one_mul] using
      mul_dvd_mul ((hx.pow a.val).dvd (a := 1)) (pow_dvd_pow_of_dvd hd d)

private lemma jet_matrix_entry {N : ℕ} {I : Type*} [Fintype I] (n : I ≃ Fin N)
    {P : R[X]} (hd : P.natDegree < N) (Z x : R) (a : ℕ) :
    ∑ k, (jet Z x (X ^ (n k).val)).coeff a * P.coeff (n k) =
      (jet Z x P).coeff a := by
  rw [Equiv.sum_comp n (fun i => (jet Z x (X ^ i.val)).coeff a * P.coeff i),
    Fin.sum_univ_eq_sum_range (fun i => (jet Z x (X ^ i)).coeff a * P.coeff i)]
  conv_rhs =>
    rw [P.as_sum_range_C_mul_X_pow' hd, map_sum, finsetSum_coeff]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul, jet_C, coeff_C_mul, mul_comm]

abbrev Mat (d : ℕ) (S : Type*) := Matrix (Fin d) (Fin d) S

def jcol (d : ℕ) (Z x : R) (j : ℕ) : Fin d → R :=
  fun a => (jet Z x (X ^ j)).coeff a

open scoped Matrix

theorem jet_recurrence [IsDomain R] (h : Geo q Z l) (d : ℕ) :
    ∃ A : Fin l → Mat d R, ∀ j < d * l,
      Z ^ d • jcol d Z (q ^ l) j = ∑ i, A i *ᵥ jcol d Z (q ^ i.val) j := by
  let n : Fin l × Fin d ≃ Fin (d * l) := Fintype.equivOfCardEq (by simp [mul_comm])
  choose P e g hd he hJ one tri hL using test (d := d) h
  let G := Matrix.of fun i k => g k i
  have hG : G.det = 1 := by
    rw [det_diag G (fun i => i.2) (fun i k => tri k i)]
    exact prod_eq_one fun i _ => one i
  let B := Matrix.of fun j k => (P k).coeff (n j)
  let J := Matrix.of fun (i : Fin l × Fin d) j => jcol d Z (q ^ i.1.val) (n j) i.2
  let L := Matrix.of fun a j => jcol d Z (q ^ l) (n j) a
  have hl : ∀ a k, e k ∣ (L * B) a k := fun a k =>
    dvd_trans (hL k a) (dvd_of_eq (jet_matrix_entry n (hd k) _ _ _).symm)
  obtain ⟨A, hA⟩ := span_rows (J := J) (pow_ne_zero d h.nz) he hG
    (fun i k => (jet_matrix_entry n (hd k) _ _ _).trans (hJ k i)) hl
  refine ⟨fun i => Matrix.of fun a b => A a (i, b), fun j hj => ?_⟩
  obtain ⟨k, hk⟩ := n.surjective ⟨j, hj⟩
  rw [← show (n k).val = j by rw [hk]]
  funext a
  rw [Finset.sum_apply]
  have eq := congrArg (fun M => M a k) hA
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at eq
  exact eq

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.Hermite
