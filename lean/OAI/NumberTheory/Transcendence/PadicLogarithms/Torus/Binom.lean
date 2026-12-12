module

public import OAI.NumberTheory.Transcendence.Arith.Lcm
public import Mathlib.RingTheory.Binomial

/-!
# Integral control of binomial jets

For rational `a` with denominator `n`, ordinary `choose a j` has denominator dividing
`n^(2j)`, via Vandermonde. A Taylor coefficient of degree `h` introduces additionally
only `Arith.denom j h`, the product of the first `h` lcm layers. This is crucial
for heights in the torus logarithm moves: we cannot afford either factorial costs
or the `h`th power of an lcm.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Torus

open OAI.NumberTheory.Transcendence.Arith Finset Polynomial

variable {K : Type*} [Field K] [CharZero K]

variable {R : Type*} [CommRing R]

/-- `x` has denominator dividing `n` with respect to a subring. -/
def Cleared (S : Subring R) (n : ℕ) (x : R) : Prop := n * x ∈ S

namespace Cleared

variable {S : Subring R} {n m : ℕ} {x y : R}

theorem of_mem (h : x ∈ S) : Cleared S n x := S.mul_mem (natCast_mem _ _) h

theorem one_iff : Cleared S 1 x ↔ x ∈ S := by simp [Cleared]

theorem zero : Cleared S n 0 := of_mem (S.zero_mem)

theorem mono (h : Cleared S n x) (e : n ∣ m) : Cleared S m x := by
  obtain ⟨d,rfl⟩ := e
  unfold Cleared
  rw [mul_comm n, Nat.cast_mul, mul_assoc]
  exact S.mul_mem (natCast_mem _ _) h

theorem mul (hx : Cleared S n x) (hy : Cleared S m y) : Cleared S (n*m) (x*y) := by
  unfold Cleared
  rw [Nat.cast_mul, mul_mul_mul_comm]
  exact S.mul_mem hx hy

theorem mul_mem (hx : Cleared S n x) (hy : y ∈ S) : Cleared S n (x*y) := by
  simpa using hx.mul (one_iff.mpr hy)

theorem add (hx : Cleared S n x) (hy : Cleared S n y) : Cleared S n (x+y) := by
  unfold Cleared; rw [mul_add]; exact S.add_mem hx hy

theorem sub (hx : Cleared S n x) (hy : Cleared S n y) : Cleared S n (x-y) := by
  unfold Cleared; rw [mul_sub]; exact S.sub_mem hx hy

theorem sum {ι : Type*} {s : Finset ι} {f : ι → R} (h : ∀ i ∈ s, Cleared S n (f i)) :
    Cleared S n (∑ i ∈ s, f i) := by
  unfold Cleared; rw [mul_sum]; exact S.sum_mem h

theorem absorb (h : Cleared S n (m * x)) : Cleared S (n*m) x := by
  unfold Cleared; rw [Nat.cast_mul, mul_assoc]; exact h

theorem mem_bot (h : Cleared (⊥ : Subring R) n x) : ∃ z : ℤ, n * x = z := by
  obtain ⟨z,hz⟩ := Subring.mem_bot.mp h
  exact ⟨z,hz.symm⟩

end Cleared

theorem choose_intCast_mem [BinomialRing R] (S : Subring R) (c : ℤ) (j : ℕ) :
    Ring.choose (c : R) j ∈ S := by
  change Ring.choose (Int.castRingHom R c) j ∈ S
  rw [← Ring.map_choose]
  exact intCast_mem S _

theorem choose_cleared' [BinomialRing R] (S : Subring R) {a : R} {n : ℕ}
    (ha : Cleared ⊥ n a) (j : ℕ) : Cleared S (n ^ (2*j-1)) (Ring.choose a j) := by
  induction j using Nat.strong_induction_on generalizing a with
  | h j ih =>
  cases j with
  | zero =>
    rw [Ring.choose_zero_right]
    exact .of_mem (S.one_mem)
  | succ j =>
    have add (k : ℕ) : Cleared S (n ^ (2*j))
        (Ring.choose (a * k) (j+1) - k * Ring.choose a (j+1)) := by
      induction k with
      | zero =>
        rw [Nat.cast_zero, mul_zero, Ring.choose_zero_succ, zero_mul, sub_zero]
        exact .zero
      | succ k hk =>
        rw [Nat.cast_succ, mul_add, mul_one, Ring.add_choose_eq _ (.all ..),
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          sum_range_succ, sum_range_succ']
        simp only [Nat.sub_self, tsub_zero, Ring.choose_zero_right, one_mul, mul_one]
        rw [add_mul, one_mul, add_right_comm _ (Ring.choose a (j+1)), add_sub_add_right_eq_sub,
          add_sub_assoc]
        refine Cleared.add (.sum fun i hi => ?_) hk
        rw [mem_range] at hi
        exact ((ih _ (by omega) (ha.mul_mem (natCast_mem _ _))).mul
          (ih _ (by omega) ha)).mono (by rw [← pow_add]; apply pow_dvd_pow; omega)
    obtain ⟨z,hz⟩ := ha.mem_bot
    specialize add n
    rw [mul_comm a, hz] at add
    have h := (Cleared.of_mem (choose_intCast_mem S z (j+1))).sub add
    rw [sub_sub_cancel] at h
    rw [show 2*(j+1)-1=2*j+1 by omega, pow_succ]
    exact h.absorb

theorem choose_cleared [BinomialRing R] (S : Subring R) {a : R} {n : ℕ}
    (ha : Cleared ⊥ n a) (j : ℕ) : Cleared S (n ^ (2*j)) (Ring.choose a j) :=
  (choose_cleared' S ha j).mono (pow_dvd_pow _ (by omega))

theorem denom_succ_dvd (m k : ℕ) :
    denom m k * (m+1) ∣ denom (m+1) (k+1) := by
  have hz : m+1 ≠ 0 := Nat.succ_ne_zero m
  refine (Nat.factorization_prime_le_iff_dvd
    (mul_ne_zero (denom.ne_zero _ _) hz) (denom.ne_zero _ _)).mp fun p hp => ?_
  have hcnt : ∑ b ∈ range (m+1), (if p^(b+1) ∣ m+1 then 1 else 0) = (m+1).factorization p := by
    have : {b ∈ range (m+1) | p^(b+1) ∣ m+1} = range ((m+1).factorization p) := by
      ext
      rw [mem_filter, mem_range, hp.pow_dvd_iff_le_factorization hz, mem_range]
      have := Nat.factorization_lt p hz
      omega
    rw [sum_boole, this, card_range, Nat.cast_id]
  rw [Nat.factorization_mul (denom.ne_zero _ _) hz, Finsupp.add_apply,
    denom.factorization _ (Nat.le_succ m) hp, denom.factorization _ le_rfl hp,
    ← hcnt, ← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  rw [Nat.succ_div]
  split <;> omega

theorem succ_mul_choose [BinomialRing R] (r : R) (j : ℕ) :
    ((j+1:ℕ) : R) * Ring.choose r (j+1) = Ring.choose r j * (r-j) := by
  simpa using Ring.choose_smul_choose r (Nat.le_succ j)

theorem coeff_choose_sub_one [BinomialRing R] [BinomialRing R[X]] {S : Subring R} {b : R}
    (hb : b ∈ S) (j h : ℕ) :
    Cleared S (denom j h) ((Ring.choose (X * C b - 1) j).coeff h) := by
  induction j generalizing h with
  | zero =>
    rw [Ring.choose_zero_right, coeff_one]
    split
    · exact .of_mem S.one_mem
    · exact .zero
  | succ j ih =>
    set p := X * C b - 1
    have heq : (↑(j+1:ℕ) : R[X]) * (Ring.choose p (j+1) + Ring.choose p j) =
        Ring.choose p j * X * C b := by
      rw [mul_add, succ_mul_choose, Nat.cast_add, Nat.cast_one]
      unfold p
      ring
    rw [← map_natCast (C (R := R))] at heq
    replace heq := congrArg (fun q => Polynomial.coeff q h) heq
    rw [coeff_C_mul, coeff_add, coeff_mul_C] at heq
    suffices cur : Cleared S (denom (j+1) h)
        ((Ring.choose p (j+1)).coeff h + (Ring.choose p j).coeff h) by
      have := cur.sub ((ih h).mono (denom.dvd_mono (by omega) le_rfl))
      rwa [add_sub_cancel_right] at this
    cases h with
    | zero =>
      rw [← constantCoeff_apply, ← constantCoeff_apply, ← map_add,
        add_comm _ (Ring.choose p j), ← Ring.choose_succ_succ, Ring.map_choose]
      have : constantCoeff (p + 1) = 0 := by simp [p]
      rw [this, Ring.choose_zero_succ]
      exact .zero
    | succ h =>
      refine Cleared.mono (Cleared.absorb ?_) (denom_succ_dvd j h)
      rw [heq, coeff_mul_X]
      exact (ih h).mul_mem hb

theorem coeff_choose_cleared [BinomialRing R] [BinomialRing R[X]]
    {S : Subring R} {a b : R} {n : ℕ}
    (ha : Cleared ⊥ n a) (hb : b ∈ S) (j h : ℕ) :
    Cleared S (n^(2*j) * denom j h) ((Ring.choose (C a + X * C b) j).coeff h) := by
  rw [show C a + X * C b = C (a+1) + (X * C b - 1) by rw [map_add, map_one]; ring,
    Ring.add_choose_eq _ (.all ..), finsetSum_coeff]
  refine Cleared.sum fun ij hij => ?_
  rw [← Ring.map_choose, coeff_C_mul]
  have := mem_antidiagonal.mp hij
  refine ((choose_cleared S (ha.add (.of_mem (one_mem _))) ij.1).mul
    (coeff_choose_sub_one hb ij.2 h)).mono ?_
  exact mul_dvd_mul (pow_dvd_pow _ (by omega)) (denom.dvd_mono (by omega) le_rfl)

/-- Common denominator for a degree-`j` binomial's coefficients through order `h`. -/
def binDen (n j h : ℕ) : ℕ := n^(2*j) * denom j h

theorem binDen.pos {n : ℕ} (hn : 0 < n) (j h : ℕ) : 0 < binDen n j h :=
  mul_pos (pow_pos hn _) (denom.pos ..)

theorem binDen.mono {n j h j' h' : ℕ} (hj : j ≤ j') (hh : h ≤ h') :
    binDen n j h ∣ binDen n j' h' :=
  mul_dvd_mul (pow_dvd_pow _ (by omega)) (denom.dvd_mono hj hh)

def ClearsJet (S : Subring R) (r d : ℕ) (p : R[X]) : Prop :=
  ∀ h, h < r → Cleared S d (p.coeff h)

namespace ClearsJet
variable {S : Subring R} {p q : R[X]} {r d e : ℕ}

theorem mono (hp : ClearsJet S r d p) (h : d ∣ e) :
    ClearsJet S r e p :=
  fun i hi => (hp i hi).mono h

theorem mul (hp : ClearsJet S r d p) (hq : ClearsJet S r e q) :
    ClearsJet S r (d*e) (p*q) := by
  intro h hh
  rw [coeff_mul]
  refine Cleared.sum fun ij hij => ?_
  have := mem_antidiagonal.mp hij
  exact (hp _ (by omega)).mul (hq _ (by omega))

theorem sum {ι : Type*} {s : Finset ι} {f : ι → R[X]}
    (h : ∀ i ∈ s, ClearsJet S r d (f i)) :
    ClearsJet S r d (∑ i ∈ s, f i) := by
  intro j hj
  rw [finsetSum_coeff]
  exact Cleared.sum fun i hi => h i hi j hj

theorem C_mul {x : R} (hx : Cleared S d x) (hp : ClearsJet S r e p) :
    ClearsJet S r (d*e) (C x * p) := by
  intro h hh
  rw [coeff_C_mul]
  exact hx.mul (hp h hh)

theorem C_mul_mem {x : R} (hx : x ∈ S) (hp : ClearsJet S r e p) :
    ClearsJet S r e (C x * p) := by
  simpa only [one_mul] using hp.C_mul (Cleared.one_iff.mpr hx)

theorem choose [BinomialRing R] [BinomialRing R[X]]
    {a b : R} {n m j : ℕ} (ha : Cleared ⊥ n a) (hb : b ∈ S) (hj : j ≤ m) :
    ClearsJet S r (binDen n m r) (Ring.choose (C a + X * C b) j) :=
  fun h hh => (coeff_choose_cleared ha hb j h).mono (binDen.mono hj hh.le)
end ClearsJet

/-! ## The cardinal polynomials -/

variable {m : ℕ}

section
variable [BinomialRing R]

/-- The Lagrange cardinal polynomial on nodes `0..m-1`. -/
noncomputable def cardinal (i : Fin m) (x : R) : R :=
  Ring.choose x i * Ring.choose ((↑(m-1 : ℕ) : R) - x) (m-1-i)

theorem map_cardinal {R' F : Type*} [CommRing R'] [BinomialRing R']
    [FunLike F R R'] [RingHomClass F R R']
    (f : F) (i : Fin m) (x : R) : f (cardinal i x) = cardinal i (f x) := by
  rw [cardinal, cardinal, map_mul, Ring.map_choose, Ring.map_choose, map_sub, map_natCast]

theorem cardinal_fin (i j : Fin m) :
    cardinal i (j.val : R) = if i = j then (1 : R) else 0 := by
  rw [cardinal, ← Nat.cast_sub (by omega), Ring.choose_natCast, Ring.choose_natCast]
  split
  next h => simp [h]
  next h =>
    obtain lt|lt := lt_or_gt_of_ne h
    · rw [Nat.choose_eq_zero_of_lt (show m-1-j < m-1-i by omega), Nat.cast_zero, mul_zero]
    · rw [Nat.choose_eq_zero_of_lt (show j.val < i.val by omega), Nat.cast_zero, zero_mul]

variable [BinomialRing R[X]]

theorem ClearsJet.cardinal {S : Subring R} {a b : R} {n r : ℕ}
    (ha : Cleared ⊥ n a) (hb : b ∈ S) (i : Fin m) :
    ClearsJet S r (binDen n m r ^ 2) (cardinal i (C a + X * C b)) := by
  rw [sq, Torus.cardinal,
    show ↑(m-1 : ℕ) - (C a + X * C b) =
      C (↑(m-1 : ℕ) - a) + X * C (-b) by simp only [map_sub, map_natCast, map_neg]; ring]
  exact (ClearsJet.choose ha hb i.isLt.le).mul (.choose
    ((Cleared.of_mem (natCast_mem _ _)).sub ha) (S.neg_mem hb) (by omega))

end

noncomputable section

/-- Interpolate values at integer nodes. -/
def interp (p : Fin m → K) : K[X] :=
  ∑ i, C (p i) * cardinal i X

theorem eval_cardinal (i : Fin m) (x : K) (p : K[X]) :
    (cardinal i p).eval x = cardinal i (p.eval x) :=
  map_cardinal (evalRingHom x) i p

theorem comp_cardinal (i : Fin m) (p q : K[X]) :
    (cardinal i p).comp q = cardinal i (p.comp q) :=
  map_cardinal (compRingHom q) i p

variable {L : Type*} [Field L] [CharZero L]

theorem polyMap_cardinal (i : Fin m) (p : K[X]) (f : K →+* L) :
    (cardinal i p).map f = cardinal i (p.map f) :=
  map_cardinal (mapRingHom f) i p

theorem interp_eval (p : Fin m → K) (x : K) :
    (interp p).eval x = ∑ i, p i * cardinal i x := by
  simp only [interp, eval_finsetSum, eval_mul, eval_C, eval_cardinal, eval_X]

theorem interp_comp (p : Fin m → K) (q : K[X]) :
    (interp p).comp q = ∑ i, C (p i) * cardinal i q := by
  simp only [interp, Polynomial.sum_comp, mul_comp, C_comp, comp_cardinal, X_comp]

theorem interp_map (p : Fin m → K) (f : K →+* L) :
    (interp p).map f = interp (fun i => f (p i)) := by
  simp only [interp, Polynomial.map_sum, Polynomial.map_mul, map_C, polyMap_cardinal, map_X]

theorem interp_eval_fin (p : Fin m → K) (i : Fin m) :
    (interp p).eval (i.val : K) = p i := by
  simp [interp_eval, cardinal_fin]

theorem natDegree_choose {q : K[X]} (hq : q.natDegree ≤ 1) (j : ℕ) :
    (Ring.choose q j).natDegree ≤ j := by
  induction j with
  | zero => rw [Ring.choose_zero_right, natDegree_one]
  | succ j ih =>
    have hu : IsUnit (↑(j+1:ℕ) : K) :=
      isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
    rw [← natDegree_C_mul_of_isUnit hu, map_natCast, succ_mul_choose]
    exact natDegree_mul_le.trans (Nat.add_le_add ih
      ((natDegree_sub_le ..).trans (max_le hq (by simp))))

theorem natDegree_cardinal (i : Fin m) {q : K[X]} (hq : q.natDegree ≤ 1) :
    (cardinal i q).natDegree ≤ m-1 :=
  natDegree_mul_le.trans ((Nat.add_le_add (natDegree_choose hq _)
    (natDegree_choose ((natDegree_sub_le ..).trans (max_le (by simp) hq)) _)).trans (by omega))

theorem natDegree_interp (hm : 0 < m) (p : Fin m → K) :
    (interp p).natDegree < m := by
  refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (fun i _ =>
    (natDegree_C_mul_le ..).trans (natDegree_cardinal i (le_of_eq natDegree_X)))) ?_
  omega

theorem interp_eq {q : K[X]} (hq : q.natDegree < m) :
    interp (fun i : Fin m => q.eval (i.val : K)) = q := by
  refine eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun i : Fin m => (i.val : K))
    (fun i j h => Fin.ext (Nat.cast_injective h))
    (fun i => interp_eval_fin ..) ?_
  rw [Fintype.card_fin]
  exact max_lt (natDegree_interp (by omega) _) hq

theorem cardinal_add (i : Fin m) (x y : K) :
    cardinal i (x+y) = ∑ j : Fin m, cardinal i (x+j.val) * cardinal j y := by
  have := i.isLt
  have deg : (cardinal i (C x + X)).natDegree < m :=
    (natDegree_cardinal i ((natDegree_add_le ..).trans (by simp))).trans_lt (by omega)
  simpa only [interp_eval, eval_cardinal, eval_add, eval_C, eval_X] using
    congrArg (eval y) (interp_eq deg).symm

theorem ClearsJet.interp {S : Subring K} {p : Fin m → K} (hp : ∀ i, p i ∈ S)
    {a b : K} {n r : ℕ} (ha : Cleared ⊥ n a) (hb : b ∈ S) :
    ClearsJet S r (binDen n m r ^ 2) ((interp p).comp (C a + X * C b)) := by
  rw [interp_comp]
  exact .sum fun i _ => ClearsJet.C_mul_mem (hp i) (.cardinal ha hb i)

end

/-! ## Archimedean bounds -/

theorem norm_choose (x : ℂ) (j : ℕ) :
    ‖Ring.choose x j‖ ≤ Real.exp (‖x‖ + j) := by
  refine le_trans ?_ (Real.pow_div_factorial_le_exp _ (by positivity) j)
  rw [le_div_iff₀' (by positivity)]
  induction j with
  | zero => simp
  | succ j ih =>
    have h : (↑(j+1:ℕ) : ℝ) * ‖Ring.choose x (j+1)‖ =
        ‖Ring.choose x j‖ * ‖x-j‖ := by
      rw [← Complex.norm_natCast, ← norm_mul, succ_mul_choose, norm_mul]
    rw [Nat.factorial_succ, Nat.cast_mul, mul_comm _ (j.factorial : ℝ), mul_assoc, h,
      ← mul_assoc, pow_succ]
    have hx : ‖x-j‖ ≤ ‖x‖ + j := by simpa using norm_sub_le x (j:ℂ)
    exact (mul_le_mul ih hx (by positivity) (by positivity)).trans (by gcongr <;> omega)

theorem norm_cardinal (i : Fin m) (x : ℂ) :
    ‖cardinal i x‖ ≤ Real.exp (2 * (‖x‖ + m)) := by
  rw [cardinal, norm_mul]
  refine (mul_le_mul (norm_choose ..) (norm_choose ..) (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have h := norm_sub_le (↑(m-1 : ℕ) : ℂ) x
  rw [Complex.norm_natCast] at h
  rw [Nat.cast_sub (show i.val ≤ m-1 by omega)]
  have : (↑(m-1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le ..
  linarith

theorem norm_interp_eval {p : Fin m → ℂ} {a : ℝ} (h : ∀ i, ‖p i‖ ≤ Real.exp a)
    (x : ℂ) :
    ‖(interp p).eval x‖ ≤ Real.exp (m + (a + 2 * (‖x‖ + m))) := by
  rw [interp_eval, Real.exp_add, Real.exp_add]
  refine (norm_sum_le_of_le _ (fun i _ => (norm_mul_le _ _).trans
    (mul_le_mul (h i) (norm_cardinal ..) (by positivity) (by positivity)))).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp _ |>.trans' (by linarith)) (by positivity)

theorem binDen.log_le {n : ℕ} (hn : 0 < n) (j h : ℕ) :
    Real.log (binDen n j h) ≤ 2 * j * Real.log n + 7 * j * (1 + Real.log h) := by
  rw [binDen, Nat.cast_mul, Real.log_mul (by positivity)
    (Nat.cast_ne_zero.mpr (denom.ne_zero _ _)), Nat.cast_pow,
    Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
  gcongr
  exact denom.log_bound ..

end OAI.NumberTheory.Transcendence.PadicLogarithms.Torus
