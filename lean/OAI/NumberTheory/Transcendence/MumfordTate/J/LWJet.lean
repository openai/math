module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Prime.Factorial

/-!
# A dimension count via derivatives

Derivation calculations used for the LW argument. Key estimate:
many points force large dimension in a low-cost filtered piece, provided
we have an auxiliary function of high order relative to its cost.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J.LW

open Finset Module

variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]

def dn (δ : Derivation K R R) (n : ℕ) : End K R :=
  δ.toLinearMap ^ n

section
variable (δ : Derivation K R R)

@[simp] theorem dn_zero (x : R) : dn δ 0 x = x := rfl

@[simp] theorem dn_one (x : R) : dn δ 1 x = δ x := rfl

theorem dn_succ (i : ℕ) (x : R) : dn δ (i+1) x = dn δ i (δ x) := rfl

theorem dn_iter (n : ℕ) (x : R) : dn δ n x = δ^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (δ x)

theorem dn_succ' (i : ℕ) (x : R) : dn δ (i+1) x = δ (dn δ i x) := by
  rw [dn_iter, dn_iter]
  exact Function.iterate_succ_apply' _ _ _

theorem dn_mul (n : ℕ) (x y : R) :
    dn δ n (x*y) = ∑ ij ∈ antidiagonal n,
      n.choose ij.1 * (dn δ ij.1 x * dn δ ij.2 y) := by
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    rw [dn_succ, δ.leibniz, smul_eq_mul, smul_eq_mul, mul_comm y, map_add, ih, ih,
      sum_antidiagonal_choose_succ_mul (fun i j => dn δ i x * dn δ j y) n]
    simp only [dn_succ]
    congr 1
    apply sum_congr rfl
    intro ij hij
    rw [← mem_antidiagonal.mp hij, Nat.choose_symm_add]

theorem dn_mul_const (n : ℕ) {x : R} (hx : δ x = 0) (y : R) :
    dn δ n (x*y) = x * dn δ n y := by
  induction n generalizing y with
  | zero => rfl
  | succ i ih => rw [dn_succ, δ.leibniz, hx, smul_zero, add_zero, smul_eq_mul, ih, dn_succ]

end

section Order

variable (δ : Derivation K R R) (e : R →ₐ[K] K)

def Vanishes (f : R) (n : ℕ) : Prop :=
  ∀ i < n, e (dn δ i f) = 0

def ExactOrder (f : R) (n : ℕ) : Prop :=
  Vanishes δ e f n ∧ e (dn δ n f) ≠ 0

theorem vanishes_zero (f : R) : Vanishes δ e f 0 := by
  intro i hi
  omega

variable {δ e} {f g : R} {m n : ℕ}

theorem Vanishes.mul (hf : Vanishes δ e f m) (hg : Vanishes δ e g n) :
    Vanishes δ e (f*g) (m+n) := by
  intro i hi
  rw [dn_mul, map_sum]
  apply sum_eq_zero
  intro jk hjk
  rw [map_mul, map_mul]
  rw [mem_antidiagonal] at hjk
  by_cases h : jk.1 < m
  · rw [hf _ h, zero_mul, mul_zero]
  · rw [hg _ (by omega), mul_zero, mul_zero]

theorem Vanishes.leading_mul (hf : Vanishes δ e f m) (hg : Vanishes δ e g n) :
    e (dn δ (m+n) (f*g)) =
      (m+n).choose m * (e (dn δ m f) * e (dn δ n g)) := by
  rw [dn_mul, map_sum, sum_eq_single_of_mem (m,n) (mem_antidiagonal.mpr rfl)]
  · rw [map_mul, map_natCast, map_mul]
  intro jk hjk h
  rw [mem_antidiagonal] at hjk
  simp only [Ne, Prod.ext_iff] at h
  rw [map_mul, map_mul]
  by_cases hj : jk.1 < m
  · rw [hf _ hj, zero_mul, mul_zero]
  · rw [hg _ (by omega), mul_zero, mul_zero]

theorem Vanishes.leading_mul_right (hf : Vanishes δ e f m) (g : R) :
    e (dn δ m (f*g)) = e (dn δ m f) * e g := by
  simpa using hf.leading_mul (vanishes_zero δ e g)

variable {p : ℕ} [Fact p.Prime] [CharP K p]

theorem ExactOrder.mul (hf : ExactOrder δ e f m) (hg : ExactOrder δ e g n)
    (hp : m+n < p) : ExactOrder δ e (f*g) (m+n) := by
  refine ⟨hf.1.mul hg.1, ?_⟩
  rw [hf.1.leading_mul hg.1]
  refine mul_ne_zero ?_ (mul_ne_zero hf.2 hg.2)
  rw [Nat.choose_symm_add, Ne, CharP.cast_eq_zero_iff K p]
  intro h
  apply hp.not_ge
  apply ((Fact.out : p.Prime).dvd_factorial).mp
  rw [← Nat.add_choose_mul_factorial_mul_factorial]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _

theorem ExactOrder.pow (hf : ExactOrder δ e f m) (a : ℕ) (hp : a*m < p) :
    ExactOrder δ e (f^a) (a*m) := by
  induction a with
  | zero =>
    rw [zero_mul, pow_zero]
    exact ⟨vanishes_zero _ _ _, by simp⟩
  | succ a ih =>
    rw [Nat.succ_mul] at *
    rw [pow_succ]
    exact (ih (by omega)).mul hf hp

end Order

variable {S : Type*} (δ : Derivation K R R) (atPt : S → R →ₐ[K] K)

def vanishIdeal (N : ℕ) : Ideal R where
  carrier := {f | ∀ s, Vanishes δ (atPt s) f N}
  zero_mem' _ _ _ := by rw [map_zero, map_zero]
  add_mem' hf hg s i hi := by rw [map_add, map_add, hf s i hi, hg s i hi, add_zero]
  smul_mem' x f hf s := by
    simpa using ((vanishes_zero _ _ x).mul (hf s))

variable {δ atPt}

theorem vanishIdeal_zero_iff {N : ℕ} (f : R) :
    Ideal.Quotient.mkₐ K (vanishIdeal δ atPt N) f = 0 ↔
      ∀ s, Vanishes δ (atPt s) f N :=
  Ideal.Quotient.eq_zero_iff_mem

/-- Triangular independence: given an interpolating family at order zero,
multiply it into an exact-order function for each order. -/
theorem jet_count [Fintype S] {N : ℕ} (f : Fin N → R)
    (hf : ∀ i s, ExactOrder δ (atPt s) (f i) i.val)
    (lag : S → R) (hone : ∀ s, atPt s (lag s) = 1)
    (hzero : ∀ s t, s ≠ t → atPt t (lag s) = 0)
    (V : Submodule K (R ⧸ vanishIdeal δ atPt N)) [Module.Finite K V]
    (hV : ∀ i s, Ideal.Quotient.mkₐ K _ (f i * lag s) ∈ V) :
    N * Fintype.card S ≤ finrank K V := by
  let w : Fin N × S → V :=
    fun z => ⟨_, hV z.1 z.2⟩
  suffices h : LinearIndependent K w from by
    simpa using h.fintype_card_le_finrank
  rw [Fintype.linearIndependent_iff]
  intro q hq
  have hv : ∀ s, Vanishes δ (atPt s) (∑ z, q z • (f z.1 * lag z.2)) N :=
    (vanishIdeal_zero_iff _).mp (by
      simpa only [map_sum, map_smul, map_zero] using! congrArg V.subtype hq)
  rintro ⟨i,s⟩
  induction i using WellFoundedLT.induction generalizing s with
  | ind i ih =>
    have h := hv s i i.isLt
    simp only [map_sum, map_smul, smul_eq_mul] at h
    rw [sum_eq_single_of_mem (i,s) (mem_univ _)] at h
    · dsimp only at h
      rw [(hf i s).1.leading_mul_right, hone, mul_one] at h
      exact (mul_eq_zero.mp h).resolve_right (hf i s).2
    rintro ⟨j,t⟩ _ hne
    dsimp only
    rcases lt_trichotomy j i with hji|rfl|hij
    · rw [ih _ hji, zero_mul]
    · have hts : t ≠ s := fun hts => hne (Prod.ext rfl hts)
      rw [(hf j s).1.leading_mul_right, hzero _ _ hts, mul_zero, mul_zero]
    · rw [(hf j s).1.mul (vanishes_zero _ _ _) _ hij, mul_zero]

/-! ### Accounting with filtered pieces -/

/-- How much multiplication by a given element increases degree in the given
filtration. -/
def Cost (V : ℕ →o Submodule K R) (x : R) (n : ℕ) : Prop :=
  ∀ ⦃j y⦄, y ∈ V j → x * y ∈ V (n+j)

section
variable {V : ℕ →o Submodule K R} {x y : R} {m n : ℕ}

theorem Cost.mono (h : Cost V x n) (h' : n ≤ m) : Cost V x m :=
  fun _ _ hy => V.mono (Nat.add_le_add_right h' _) (h hy)

theorem Cost.mem (h : Cost V x n) (h1 : (1:R) ∈ V 0) : x ∈ V n := by simpa using h h1

theorem Cost.add (hx : Cost V x n) (hy : Cost V y n) : Cost V (x+y) n := by
  intro _ _ hz
  rw [add_mul]
  exact Submodule.add_mem _ (hx hz) (hy hz)

theorem Cost.sub (hx : Cost V x n) (hy : Cost V y n) : Cost V (x-y) n := by
  intro _ _ hz
  rw [sub_mul]
  exact Submodule.sub_mem _ (hx hz) (hy hz)

theorem Cost.mul (hx : Cost V x n) (hy : Cost V y m) : Cost V (x*y) (n+m) := by
  intro _ _ hz
  rw [mul_assoc, add_assoc]
  exact hx (hy hz)

theorem cost_one : Cost V (1:R) 0 := by
  intro _ _ hz
  rw [one_mul, zero_add]
  exact hz

theorem Cost.pow (hx : Cost V x n) (a : ℕ) : Cost V (x^a) (a*n) := by
  induction a with
  | zero => rw [pow_zero, zero_mul]; exact cost_one
  | succ a ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hx

theorem cost_scalar (c : K) : Cost V (algebraMap K R c) 0 := by
  intro _ _ hz
  rw [zero_add, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ hz

theorem cost_sum {ι : Type*} (s : Finset ι) (f : ι → R)
    (h : ∀ i ∈ s, Cost V (f i) n) : Cost V (∑ i ∈ s, f i) n := by
  intro _ _ hz
  rw [sum_mul]
  exact Submodule.sum_mem _ (fun i hi => h i hi hz)

theorem cost_prod {ι : Type*} (s : Finset ι) (f : ι → R) (d : ι → ℕ)
    (h : ∀ i, Cost V (f i) (d i)) : Cost V (∏ i ∈ s, f i) (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (cost_one (V := V))
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact (h i).mul ih

open MvPolynomial in
theorem cost_poly {ι : Type*} (q : MvPolynomial ι K →ₐ[K] R)
    (f : MvPolynomial ι K) (h : f.totalDegree ≤ m) (hv : ∀ i, Cost V (q (X i)) n) :
    Cost V (q f) (m*n) := by
  rw [f.as_sum, map_sum]
  apply cost_sum
  intro v hv'
  rw [monomial_eq, map_mul, show C _ = algebraMap K _ _ from rfl, AlgHom.commutes,
    Finsupp.prod, map_prod]
  simp only [map_pow]
  apply ((cost_scalar _).mul (cost_prod _ _ _ (fun i => (hv i).pow _))).mono
  rw [zero_add, ← sum_mul]
  exact Nat.mul_le_mul_right _ ((le_totalDegree hv').trans h)

end

/-- Apply the jet count with a single auxiliary polynomial H
of order m, blocks of length m filled out using a function Z of order 1. -/
theorem block_count [Fintype S] {p : ℕ} [Fact p.Prime] [CharP K p]
    {m e : ℕ} (hm : 0 < m) (hp : e*m < p)
    (H Z : R) (hH : ∀ s, ExactOrder δ (atPt s) H m)
    (hZ : ∀ s, ExactOrder δ (atPt s) Z 1)
    (lag : S → R) (hone : ∀ s, atPt s (lag s) = 1)
    (hzero : ∀ s t, s ≠ t → atPt t (lag s) = 0)
    (V : ℕ →o Submodule K (R ⧸ vanishIdeal δ atPt (e*m))) (h1 : (1:_) ∈ V 0)
    (hfin : ∀ n, Module.Finite K (V n))
    {a b c : ℕ}
    (cH : Cost V (Ideal.Quotient.mkₐ K _ H) a)
    (cZ : Cost V (Ideal.Quotient.mkₐ K _ Z) b)
    (clag : ∀ s, Cost V (Ideal.Quotient.mkₐ K _ (lag s)) c) :
    e*m * Fintype.card S ≤ finrank K (V (e*a + m*b + c)) := by
  refine jet_count (fun i => H^(i.val / m) * Z^(i.val % m)) ?_ lag hone hzero _ ?_
  · intro i s
    have hi : i.val / m * m + i.val % m * 1 = i.val := by
      rw [mul_one, Nat.div_add_mod']
    have ha := (hH s).pow (i.val / m) (p := p) (by omega)
    have hb := (hZ s).pow (i.val % m) (p := p) (by omega)
    simpa only [hi] using ha.mul hb (p := p) (by omega)
  · intro i s
    rw [map_mul, map_mul, map_pow, map_pow]
    apply Cost.mem _ h1
    exact
      (((cH.pow _).mono (Nat.mul_le_mul_right _ ((Nat.div_lt_iff_lt_mul hm).mpr i.isLt).le)).mul
       ((cZ.pow _).mono (Nat.mul_le_mul_right _ (Nat.mod_lt _ hm).le))).mul (clag s)

/-! ### Monic filtration -/

section
variable (K) (x y : R) (r : ℕ)

/-- Span of xⁱyʲ with i ≤ n, j < r. -/
def pieces : ℕ →o Submodule K R where
  toFun n := Submodule.span K
    (Set.range (fun v : Fin (n+1) × Fin r => x^v.1.val * y^v.2.val))
  monotone' := by
    intro a b h
    apply Submodule.span_mono
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact ⟨⟨⟨i.val,by omega⟩,j⟩,rfl⟩

theorem pieces_fin (n : ℕ) : Module.Finite K (pieces K x y r n) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)

theorem pieces_dim (n : ℕ) :
    finrank K (pieces K x y r n) ≤ (n+1)*r := by
  have h : Fintype.card (Fin (n+1) × Fin r) = _ := Fintype.card_prod _ _
  rw [Fintype.card_fin, Fintype.card_fin] at h
  rw [← h]
  exact finrank_range_le_card _

theorem pieces_mono_mem {i j n : ℕ} (hi : i ≤ n) (hj : j < r) :
    x^i * y^j ∈ pieces K x y r n :=
  Submodule.subset_span (Set.mem_range.mpr ⟨(⟨i,by omega⟩,⟨j,hj⟩),rfl⟩)

theorem pieces_one (hr : 0 < r) : (1:R) ∈ pieces K x y r 0 := by
  simpa using pieces_mono_mem K x y r (le_refl 0) hr

theorem pieces_cost {z : R} {d : ℕ}
    (h : ∀ (i j : ℕ), j < r → z * (x^i * y^j) ∈ pieces K x y r (d+i)) :
    Cost (pieces K x y r) z d := by
  intro n w hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨⟨i,j⟩,rfl⟩ := hw
    exact (pieces K x y r).mono (Nat.add_le_add_left (by omega) _) (h _ _ j.isLt)
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ hw₁ hw₂ => rw [mul_add]; exact Submodule.add_mem _ hw₁ hw₂
  | smul c _ _ hw => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hw

theorem pieces_x : Cost (pieces K x y r) x 1 := by
  apply pieces_cost
  intro i j hj
  rw [← mul_assoc, ← pow_succ', add_comm]
  exact pieces_mono_mem _ _ _ _ le_rfl hj

theorem pieces_y {d : ℕ} (c : Fin r → R)
    (hm : y^r = ∑ j, c j * y^j.val)
    (hc : ∀ j, Cost (pieces K x y r) (c j) d) :
    Cost (pieces K x y r) y d := by
  apply pieces_cost
  intro i j hj
  rw [mul_left_comm, ← pow_succ']
  rcases (show j+1 ≤ r from hj).eq_or_lt with h|h
  · rw [h, hm, mul_sum]
    apply Submodule.sum_mem
    intro k _
    rw [mul_left_comm]
    exact hc k (pieces_mono_mem _ _ _ _ le_rfl k.isLt)
  · exact pieces_mono_mem _ _ _ _ (by omega) h

end

end OAI.NumberTheory.Transcendence.MumfordTate.J.LW
