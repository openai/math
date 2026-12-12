module

public import OAI.NumberTheory.Vojta.Unbounded.HigherAbc.HeightInequality
import Mathlib.Algebra.MvPolynomial.Funext
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic
import OAI.NumberTheory.Vojta.Unbounded.RadicalExtension
import OAI.NumberTheory.Vojta.Unbounded.HigherAbc.ProjectiveInvariance

/-!
# Reduction in Theorem B

For proving B it suffices:

* to suppose `[E:F] ≤ b`;
* to take representatives in the chart with first coordinate 1;
* to allow a proper exception even for triples.

Here is the interface (`NormalizedBound`) used with the asymptotic
Jacobian argument.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.HigherAbc
open MvPolynomial

/-- The bound in an affine chart. Here `m` is the projective dimension
(so `n = m+1`); `Q` is evaluated in variables `1,…,m` (zero-based), i.e.,
the second through penultimate coordinates. -/
@[expose] public def NormalizedBound : Prop :=
  ∀ (m : ℕ) (ε : ℝ) (_ : 0 < ε) (b : ℕ),
    ∃ Q : MvPolynomial (Fin m) ℚ, Q ≠ 0 ∧
    ∀ u : ℝ, 0 < u →
      ∃ C : ℝ, ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E],
        Module.finrank F E ≤ b →
        ∀ a : Fin (m + 2) → E,
          ∑ i, a i = 0 →
          (∀ i, a i ≠ 0) →
          a 0 = 1 →
          aeval (a ∘ Fin.succ ∘ Fin.castSucc) Q ≠ 0 →
            tupleHeight a ≤ (1 + ε) * (radical a + charge F E) + C * cost u F

variable {m : ℕ}

private lemma homogenize (Q : MvPolynomial (Fin m) ℚ) :
    ∃ d, ∃ P : MvPolynomial (Fin (m + 1)) ℚ, P.IsHomogeneous d ∧
      ∀ (E : Type) [Field E] [CharZero E] (x : Fin (m + 1) → E),
        x 0 = 1 → aeval x P = aeval (x ∘ Fin.succ) Q := by
  induction Q using MvPolynomial.induction_on with
  | C q =>
    exact ⟨0, C q, isHomogeneous_C _ _, by simp⟩
  | mul_X _ i ih =>
    obtain ⟨d, P, h, hp⟩ := ih
    refine ⟨d + 1, P * X i.succ, h.mul (isHomogeneous_X _ _), fun E _ _ x hx => ?_⟩
    simp [hp E x hx]
  | add _ _ ih jh =>
    obtain ⟨d, P, h, hp⟩ := ih
    obtain ⟨e, P', h', hp'⟩ := jh
    have hx (k : ℕ) : (X 0 ^ k : MvPolynomial (Fin (m + 1)) ℚ).IsHomogeneous k := by
      simpa using (isHomogeneous_X ℚ (0 : Fin (m + 1))).pow k
    refine ⟨d + e, P * X 0 ^ e + X 0 ^ d * P', (h.mul (hx e)).add ((hx d).mul h'),
      fun E _ _ x he => ?_⟩
    simp [hp E x he, hp' E x he, he]

open OAI.NumberTheory.Transcendence.Arith

-- A univariate exceptional polynomial contributes only bounded height.
public lemma tripleBound {Q : MvPolynomial (Fin 1) ℚ} (hQ : Q ≠ 0) :
    ∃ D : ℝ, ∀ (E : Type) [Field E] [NumberField E] (a : Fin 3 → E),
      a 0 = 1 → ∑ i, a i = 0 →
      aeval (a ∘ Fin.succ ∘ Fin.castSucc) Q = 0 → tupleHeight a ≤ D := by
  let S := {x : AlgebraicClosure ℚ | aeval (fun _ => x) Q = 0}
  have fin : S.Finite := by
    by_contra inf
    let f := algebraMap ℚ (AlgebraicClosure ℚ)
    apply hQ
    apply map_injective f f.injective
    apply funext_set (fun _ => S) (fun _ => inf)
    intro x hx
    rw [map_zero, map_zero, eval_map]
    have eq : x = fun _ => x 0 := _root_.funext fun i => congrArg x (Subsingleton.elim ..)
    rw [eq]
    exact hx 0 (Set.mem_univ 0)
  obtain ⟨D, hD⟩ := (fin.image (fun x => projectiveHeight ![1, x, -(1 + x)])).bddAbove
  refine ⟨D, fun E _ _ a h0 hsum haz => ?_⟩
  let j : E →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  have mem : j (a 1) ∈ S := by
    have h := comp_aeval_apply (a ∘ Fin.succ ∘ Fin.castSucc) j Q
    have eq : (fun i : Fin 1 => j ((a ∘ Fin.succ ∘ Fin.castSucc) i)) = fun _ => j (a 1) := by
      funext i
      fin_cases i
      rfl
    rw [eq, haz, map_zero] at h
    exact h.symm
  have h2 : a 2 = -(1 + a 1) := by
    rw [Fin.sum_univ_three, h0] at hsum
    exact (neg_eq_of_add_eq_zero_right hsum).symm
  have eq : (fun i => j (a i)) = ![1, j (a 1), -(1 + j (a 1))] := by
    funext i
    fin_cases i <;> simp [h0, h2]
  rw [tupleHeight_eq, ← projectiveHeight_map j a, eq]
  exact hD (Set.mem_image_of_mem _ mem)

-- Package both cases in a single exception-change lemma.
private lemma change_exception {Q : MvPolynomial (Fin m) ℚ} (hQ : Q ≠ 0) :
    ∃ (P : MvPolynomial (Fin (m + 1)) ℚ) (D : ℝ),
      P ≠ 0 ∧ P.IsHomogeneous P.totalDegree ∧ (m + 1 = 2 → P = 1) ∧
      ∀ (E : Type) [Field E] [NumberField E] (a : Fin (m + 2) → E),
        a 0 = 1 → ∑ i, a i = 0 → aeval (a ∘ Fin.castSucc) P ≠ 0 →
        aeval (a ∘ Fin.succ ∘ Fin.castSucc) Q ≠ 0 ∨ tupleHeight a ≤ D := by
  by_cases hm : m = 1
  · subst m
    obtain ⟨D, h⟩ := tripleBound hQ
    exact ⟨1, D, one_ne_zero, by rw [totalDegree_one]; exact isHomogeneous_one ..,
      fun _ => rfl, fun E _ _ a h0 hs _ => or_iff_not_imp_left.mpr fun ha =>
        h E a h0 hs (not_ne_iff.mp ha)⟩
  · obtain ⟨d, P, hom, hp⟩ := homogenize Q
    have pnz : P ≠ 0 := by
      intro pz
      apply hQ
      refine MvPolynomial.funext fun x => ?_
      let y : Fin (m + 1) → ℚ := Fin.cons 1 x
      have hy := hp ℚ y (by simp [y])
      have eq : y ∘ Fin.succ = x := by funext; simp [y]
      rw [pz, map_zero, eq] at hy
      rw [map_zero, ← aeval_eq_eval]
      exact hy.symm
    refine ⟨P, 0, pnz, by rw [hom.totalDegree pnz]; exact hom, by omega,
      fun E _ _ a h0 _ nz => .inl ?_⟩
    rw [hp E (a ∘ Fin.castSucc) h0] at nz
    exact nz

public theorem reduction (core : NormalizedBound) : OAI.NumberTheory.Vojta.Unbounded.SharpHigherAbc := by
  rintro (_ | m) hn
  · omega
  intro ε hε b _
  obtain ⟨Q, hQ, hv⟩ := core m ε hε b
  obtain ⟨P, D, hp, hom, triple, transfer⟩ := change_exception hQ
  refine ⟨P, hp, hom, triple, fun u hu => ?_⟩
  obtain ⟨c, bound⟩ := hv u hu
  let c' := max c (max D 0)
  refine ⟨c', fun F E _ _ _ _ _ a hsum hnz ok degree => ?_⟩

  -- Descend to M=F(a).
  let M := ratioField F a
  have : NumberField M := NumberField.of_tower F E M
  let a' : Fin (m + 2) → M := fun i =>
    ⟨a i / a 0, IntermediateField.subset_adjoin F _ ⟨i, 0, rfl⟩⟩
  let j := (algebraMap M E).toRatAlgHom
  let t := (a 0)⁻¹
  have ht : t ≠ 0 := inv_ne_zero (hnz _)
  have eq (i) : j (a' i) = t * a i := div_eq_inv_mul ..
  have eq' : (fun i => algebraMap M E (a' i)) = t • a := _root_.funext eq
  have h0 : a' 0 = 1 := Subtype.ext (div_self (hnz _))
  have hs : ∑ i, a' i = 0 := by
    rw [← map_eq_zero j]
    simp only [map_sum, eq, ← Finset.mul_sum, hsum, mul_zero]
  have nz (i) : a' i ≠ 0 := by
    rw [← (map_ne_zero j), eq]
    exact mul_ne_zero ht (hnz _)
  have ok' : aeval (a' ∘ Fin.castSucc) P ≠ 0 := by
    rw [← map_ne_zero j, comp_aeval_apply]
    change aeval ((fun i => algebraMap M E (a' i)) ∘ Fin.castSucc) P ≠ 0
    rw [eq', avoid_smul_iff hom _ ht]
    exact ok

  -- Height unchanged; radical plus charge goes down.
  have rad := radical_add_charge_le F E nz
  rw [eq', radical_smul a ht] at rad
  rw [← tupleHeight_smul a ht, ← eq', tupleHeight_map]
  rcases transfer M a' h0 hs ok' with good | small
  · exact (bound F M degree a' hs nz h0 good).trans <|
      add_le_add (mul_le_mul_of_nonneg_left rad (by positivity))
        (mul_le_mul_of_nonneg_right (le_max_left ..) (cost_pos F u).le)
  · have Dc : D ≤ c' := (le_max_left _ _).trans (le_max_right _ _)
    have cpos : 0 ≤ c' := (le_max_right _ _).trans (le_max_right _ _)
    calc
      tupleHeight a' ≤ c' := small.trans Dc
      _ ≤ c' * cost u F := le_mul_of_one_le_right cpos (one_le_cost F hu.le)
      _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (by positivity)
          (add_nonneg (radical_nonneg a) (charge_nonneg F E)))

end OAI.NumberTheory.Vojta.Unbounded.HigherAbc
