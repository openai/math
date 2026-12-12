module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm
import Mathlib.Data.Finsupp.Interval
import Mathlib.NumberTheory.SiegelsLemma


noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.PreimageBounds

open MvPolynomial
open Real (exp)
open scoped MvPolynomialNorm

variable {σ τ : Type}

/-- Combined budget for the degree and log ℓ¹ norm. -/
@[expose] public def Ticket (p : MvPolynomial σ ℤ) (d : ℕ) : Prop :=
  p.totalDegree ≤ d ∧ ‖p‖ ≤ exp d

namespace Ticket

variable {p q : MvPolynomial σ ℤ} {a b : ℕ}

public theorem mono (hp : Ticket p a) (hab : a ≤ b) : Ticket p b :=
  ⟨hp.1.trans hab, hp.2.trans (by gcongr)⟩

public theorem one (a : ℕ) : Ticket (1 : MvPolynomial σ ℤ) a :=
  ⟨by simp, by rw [norm_one]; exact Real.one_le_exp (by positivity)⟩

theorem mul (hp : Ticket p a) (hq : Ticket q b) : Ticket (p * q) (a + b) := by
  refine ⟨(totalDegree_mul ..).trans (Nat.add_le_add hp.1 hq.1), (norm_mul_le ..).trans ?_⟩
  rw [Nat.cast_add, Real.exp_add]
  exact mul_le_mul hp.2 hq.2 (by positivity) (by positivity)

theorem pow (hp : Ticket p a) (n : ℕ) : Ticket (p ^ n) (n * a) := by
  induction n with
  | zero => rw [pow_zero]; exact one _
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hp

theorem prod {p : τ → MvPolynomial σ ℤ} (hp : ∀ i, Ticket (p i) a) (s : Finset τ) :
    Ticket (∏ i ∈ s, p i) (s.card * a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact one _
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul, Nat.add_comm]
    exact (hp _).mul ih

end Ticket

variable [Fintype σ] [Fintype τ]

/-! Input: a rectangle; output: a cube. -/

open scoped Classical in
def box (N : σ → ℕ) : Finset (σ →₀ ℕ) :=
  Finset.Iic (Finsupp.equivFunOnFinite.symm N)

lemma mem_box (N : σ → ℕ) (d : σ →₀ ℕ) : d ∈ box N ↔ ∀ i, d i ≤ N i := by
  classical
  rw [box, Finset.mem_Iic]
  rfl

lemma box_card (N : σ → ℕ) : Fintype.card (box N) = ∏ i, (N i + 1) := by
  classical
  rw [Fintype.card_coe, box, Finsupp.card_Iic]
  simp_rw [Nat.card_Iic]
  exact Finsupp.prod_fintype _ (fun _ n => n + 1) (by simp)

open scoped Matrix.Norms.Elementwise in
/-- A short dependence on columns that are themselves polynomials. -/
lemma relation (p : τ → MvPolynomial σ ℤ) (H : ℕ)
    (hp : ∀ i, Ticket (p i) H)
    (htall : 2 * (H + 1) ^ Fintype.card σ ≤ Fintype.card τ)
    (hcols : Fintype.card τ ≤ exp H) :
    ∃ t : τ → ℤ, t ≠ 0 ∧ (∑ i, C (t i) * p i) = 0 ∧ ∀ i, ‖t i‖ ≤ exp (2 * H) := by
  classical
  let rows := box fun _ : σ => H
  have he : Fintype.card rows = (H + 1) ^ Fintype.card σ := by
    unfold rows; rw [box_card, Finset.prod_const, Finset.card_univ]
  rw [← he] at htall
  have hrow : 0 < Fintype.card rows := by rw [he]; positivity
  let A := Matrix.of fun (d : rows) i => (p i).coeff d
  obtain ⟨t, ht, ht0, htB⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le A (by omega) hrow
  refine ⟨t, ht, ?_, ?_⟩
  · ext d
    simp only [coeff_sum, coeff_C_mul, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_cases h : d ∈ rows
    · simpa [A, Matrix.mulVec, dotProduct, mul_comm] using congrFun ht0 ⟨d, h⟩
    · refine Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ?_
      by_contra hn
      have hs := mem_support_iff.mpr hn
      exact h ((mem_box ..).mpr fun j =>
        (degreeOf_le_iff.mp ((degreeOf_le_totalDegree (p i) j).trans (hp i).1)) d hs)
  · -- As in CurvePeriods.Jets.SlabExact (their general helper private);
    -- here exponent ≤ 1.
    have hA : ‖A‖ ≤ exp H := Matrix.norm_le_iff (by positivity) |>.mpr fun d i =>
      (norm_coeff_le (d : σ →₀ ℕ) (p i)).trans (hp i).2
    have hmin : 1 ≤ exp H := Real.one_le_exp (by positivity)
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mp
    refine htB.trans ?_
    rify at hrow htall
    have hd : 0 < Fintype.card τ - (Fintype.card rows : ℝ) := by linarith
    rw [two_mul, Real.exp_add]
    exact (Real.rpow_le_rpow (by positivity)
      (mul_le_mul hcols (max_le hmin hA) (by positivity) (by positivity))
      (div_nonneg hrow.le hd.le)).trans
      (Real.rpow_le_self_of_one_le (one_le_mul_of_one_le_of_one_le hmin hmin)
        ((div_le_one hd).mpr (by linarith)))

/-! Monomial substitution with denominators cleared. -/

/--
Take sides `N i` for monomials, each times the corresponding
size `D i` at most `B`. Then after substitution and clearing denominators
the monomials have cost (both degree and log norm) at most
`H = #σ * B`.

Assume a factor of two more monomials than the dimension bound
for the substituted columns. Always at most exp H monomials.
Hence a short dependence. Turn it into a relation for the rational
maps `f i / g i`.
-/
lemma rectangular (f g : σ → MvPolynomial τ ℤ) (D N : σ → ℕ) (B : ℕ)
    (hf : ∀ i, Ticket (f i) (D i))
    (hg : ∀ i, Ticket (g i) (D i))
    (hD : ∀ i, 1 ≤ D i)
    (hN : ∀ i, N i * D i ≤ B)
    (ht : 2 * (Fintype.card σ * B + 1) ^ Fintype.card τ ≤ ∏ i, (N i + 1)) :
    ∃ P : MvPolynomial σ ℤ, P ≠ 0 ∧ Ticket P (3 * (Fintype.card σ * B)) ∧
      ∀ (R : Type) [CommRing R] (x : τ → R) (y : σ → R),
        (∀ i, IsUnit (aeval x (g i))) →
        (∀ i, aeval x (f i) = y i * aeval x (g i)) →
        aeval y P = 0 := by
  classical
  let p (d : box N) := ∏ i, f i ^ d.val i * g i ^ (N i - d.val i)
  let H := Fintype.card σ * B
  have nd (d : box N) := (mem_box ..).mp d.property
  have hp (d : box N) : Ticket (p d) H := by
    unfold p H
    rw [← Finset.card_univ]
    refine Ticket.prod (fun i =>
      (((hf i).pow _).mul ((hg i).pow _)).mono ?_) _
    rw [← add_mul, Nat.add_sub_of_le (nd _ _)]
    exact hN i
  have nb (i : σ) : N i ≤ B :=
    (le_mul_of_one_le_right (by simp) (hD i)).trans (hN i)
  have hc : Fintype.card (box N) ≤ exp H := by
    unfold H
    rw [Nat.cast_mul, Real.exp_nat_mul, box_card, Nat.cast_prod,
      ← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
    push_cast
    exact (add_le_add_left (Nat.cast_le.mpr (nb i)) _).trans (Real.add_one_le_exp _)
  obtain ⟨t, ht0, htp, htB⟩ := relation p H hp (by rwa [box_card]) hc
  let P := ∑ d : box N, monomial d.val (t d)
  refine ⟨P, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro he
    apply ht0
    funext d
    simpa [P, coeff_sum, coeff_monomial, Subtype.val_inj]
      using congrArg (coeff d.val) he
  · apply totalDegree_finsetSum_le
    intro d _
    refine (totalDegree_monomial_le ..).trans (le_trans (b := H) ?_ (by omega))
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simpa [H] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (nd d i).trans (nb i))
  · refine (norm_sum_le_of_le _ fun d _ =>
      (norm_monomial ..).le.trans (htB d)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans ?_
    change _ ≤ exp (3 * H : ℕ)
    push_cast
    rw [← Real.exp_add]
    exact le_of_eq (by ring_nf)
  · intro R _ x y hu hxy
    let z := ∏ i, aeval x (g i) ^ N i
    have hz : IsUnit z := IsUnit.prod_univ_iff.mpr fun i => (hu i).pow _
    apply hz.mul_left_eq_zero.mp
    rw [← show aeval x (∑ d, C (t d) * p d) = 0 by rw [htp, map_zero]]
    unfold P
    rw [map_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [aeval_monomial, mul_assoc, map_mul, aeval_C, Finsupp.prod_fintype _ _ (by simp)]
    congr 1
    unfold z p
    rw [← Finset.prod_mul_distrib, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, map_pow, hxy, mul_pow, mul_assoc, ← pow_add,
      Nat.add_sub_of_le (nd d i)]

/-- Perron with coefficient size, for rational maps. In terms of
degree and log ℓ¹ sizes; cost bounded by a dimensional constant
times the product of input sizes. -/
public theorem perron (hst : Fintype.card σ = Fintype.card τ + 1) :
    ∃ c : ℕ, 0 < c ∧
      ∀ (D : σ → ℕ), (∀ i, 1 ≤ D i) →
      ∀ (f g : σ → MvPolynomial τ ℤ),
        (∀ i, Ticket (f i) (D i)) → (∀ i, Ticket (g i) (D i)) →
    ∃ P : MvPolynomial σ ℤ, P ≠ 0 ∧ Ticket P (c * ∏ i, D i) ∧
      ∀ (R : Type) [CommRing R] (x : τ → R) (y : σ → R),
        (∀ i, IsUnit (aeval x (g i))) →
        (∀ i, aeval x (f i) = y i * aeval x (g i)) →
        aeval y P = 0 := by
  have hpos : 0 < Fintype.card σ := by omega
  -- Write n = #τ; then #σ = n + 1. Take N_i = floor(B / D_i).
  -- Need 2 * (H+1)^n ≤ ∏ (N_i + 1).
  -- 2 * (H+1)^n * ∏ D_i ≤ B^(n+1) by choice of B.
  let C := 2 * (Fintype.card σ + 1) ^ Fintype.card τ
  refine ⟨3 * Fintype.card σ * C, by unfold C; positivity, ?_⟩
  intro D hD f g hf hg
  let B := C * ∏ i, D i
  have hprod : 0 < ∏ i, D i := Finset.prod_pos fun i _ => hD i
  have hB : 1 ≤ B := Nat.succ_le_of_lt (by unfold B C; positivity)
  rw [mul_assoc, mul_assoc]
  apply rectangular f g D (fun i => B / D i) B hf hg hD (fun i => Nat.div_mul_le_self ..)
  apply le_of_mul_le_mul_right _ hprod
  calc
    _ ≤ 2 * (Fintype.card σ * B + B) ^ Fintype.card τ * ∏ i, D i := by gcongr
    _ = B ^ Fintype.card σ := by
      nth_rw 2 [hst]
      rw [← Nat.succ_mul, mul_pow, pow_succ]
      change 2 * (((Fintype.card σ + 1) ^ _) * B ^ _) * _ = _
      nth_rw 3 [show B = 2 * (Fintype.card σ + 1) ^ Fintype.card τ * ∏ i, D i from rfl]
      ac_rfl
    _ ≤ _ := by
      rw [← Finset.prod_mul_distrib, ← Finset.card_univ, ← Finset.prod_const]
      exact Finset.prod_le_prod fun i _ => (Nat.lt_mul_div_succ B (hD i)).le.trans_eq
        (Nat.mul_comm ..)

end OAI.NumberTheory.Transcendence.PeriodBounds.PreimageBounds
