module

public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.FamilyBounds
public import OAI.NumberTheory.Transcendence.Arith.Diophantine.Eliminate
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Roots

/-!
# Height bounds for specialized polynomial roots

Bounds on a complex parameter family and the integer polynomial give bounds
for roots of the specialization. The family bound combines singleton bounds.
-/

public section

namespace OAI.NumberTheory.Transcendence.Arith

open MvPolynomial Elim

variable {ι κ : Type}

/-- Combine finitely many families into a single bound. -/
lemma HasBoundedHeightCost.cover [Fintype ι] {r : ι → ℝ}
    {τ : ι → Type} {x : (i : ι) → τ i → ℂ} (hx : ∀ i, HasBoundedHeightCost (x i) (r i))
    {y : κ → ℂ} (h : ∀ k, y k = 0 ∨ ∃ i, y k ∈ Set.range (x i)) :
    HasBoundedHeightCost y (4 * ∏ i, r i) := by
  classical
  have aux (s : Finset ι) :
      ∃ (I : Type) (z : I → ℂ), HasBoundedHeightCost z (4 * ∏ i ∈ s, r i) ∧
        ∀ i ∈ s, Set.range (x i) ⊆ Set.range z := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, mul_one]
      exact ⟨Unit, 0, .zero, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨I, z, hz, he⟩ := ih
      rw [Finset.prod_insert hi, mul_left_comm]
      refine ⟨_, _, (hx i).sumElim hz, ?_⟩
      intro j hj
      rw [Set.Sum.elim_range]
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact Set.subset_union_left
      · exact (he j hj').trans Set.subset_union_right
  obtain ⟨I, z, hz, he⟩ := aux Finset.univ
  exact hz.select (fun k => (h k).imp_right fun ⟨i, hi⟩ => he i (Finset.mem_univ _) hi)

lemma HasBoundedHeightCost.of_singletons [Finite ι] {r : ℝ} {x : ι → ℂ}
    (hx : ∀ i, HasBoundedHeightCost (fun _ : Unit => x i) r) :
    HasBoundedHeightCost x (4 * r ^ Nat.card ι) := by
  cases nonempty_fintype ι
  have h := HasBoundedHeightCost.cover (y := x) hx (fun i => Or.inr ⟨i, (), rfl⟩)
  simpa only [Finset.prod_const, Finset.card_univ, Nat.card_eq_fintype_card] using h

variable [Finite ι] {r d a : ℝ}

/-! ## Eliminate one coordinate -/

open Emb in
private lemma affineHeight_eval_le (x : ι → qbar) {p : κ → MvPolynomial ι ℤ}
    (hd : 0 ≤ d) (ha : 0 ≤ a)
    (hp : ∀ j, IntMvSize d a (p j)) :
    affineHeight (fun j => aeval x (p j)) ≤ Nat.card ι * d + (a + d * affineHeight x) := by
  have hx := Set.finite_range x
  apply ((budget_arch (by positivity)).add
    ((budget_arch ha).add ((budget_logsAff hx).mul hd))).aff
  intro v j
  change v.abv (eval₂ _ _ (p j)) ≤ _
  rw [eval₂_eq]
  refine v.abv_sum_le_of_card (card_support_exp (hp j).deg) (fun m hm => ?_)
  apply v.abv_mul_le (v.abv_intCast_le ((hp j).coeff m))
  refine (v.abv_prod_le fun i _ => v.abv_pow_le (v.abv_le_exp_logsAff hx i) (m i)).trans ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr (le_totalDegree hm)).trans (hp j).deg) (v.logsAff_nonneg hx))

private lemma specialized_coefficient_bounds (u : ι → qbar) {p : MvPolynomial (Option ι) ℤ}
    (hd : 0 ≤ d) (ha : 0 ≤ a) (hp : IntMvSize d a p) :
    let P := atTuple (fun i => (u i : ℂ)) p
    (∀ i, IsAlgebraic ℚ (P.coeff i)) ∧
      jointDegree P.coeff ≤ jointDegree u ∧
      projectiveHeight P.coeff ≤ Nat.card ι * d + (a + d * affineHeight u) := by
  let P := atTuple (fun i => (u i : ℂ)) p
  let v (j) : MvPolynomial ι ℤ := (optionEquivLeft ℤ ι p).coeff j
  have e : P.coeff = (fun j => qbar.val (aeval u (v j))) := by
    funext j
    rw [coeff_atTuple]
    let f := qbar.val.restrictScalars ℤ
    change aeval (f ∘ u) (v j) = f (aeval u (v j))
    rw [Function.comp_def, ← comp_aeval, AlgHom.comp_apply]
  dsimp only
  rw [e, jointDegree_map, projectiveHeight_map]
  refine ⟨fun _ => (Algebra.IsAlgebraic.isAlgebraic _).algHom qbar.val, ?_,
    (projectiveHeight_le_affineHeight _).trans (affineHeight_eval_le u hd ha hp.optionCoeff)⟩
  apply jointDegree_mono (Set.finite_range u)
  intro j
  let f := (jointField u).val.restrictScalars ℤ
  change aeval (f ∘ jointRep u) (v j) ∈ _
  rw [Function.comp_def, ← comp_aeval, AlgHom.comp_apply]
  exact (aeval (jointRep u) (v j)).property

lemma HasBoundedHeightCost.root {x : ι → ℂ} (hx : HasBoundedHeightCost x r) {p : MvPolynomial (Option ι) ℤ}
    (ha : 0 ≤ a) (hp : IntMvSize d a p)
    {y : ℂ} (hy : Holds x p y) :
    HasBoundedHeightCost (fun _ : Unit => y) (4 + Nat.card ι * d + a + d * r) := by
  obtain ⟨u, rfl, -, hu⟩ := hx.exists_algebraic_lift
  have hd := (Nat.cast_nonneg _).trans hp.deg
  obtain ⟨halg, hd', hh⟩ := specialized_coefficient_bounds u hd ha hp
  obtain ⟨h1, h2, h3⟩ := root_bounds hy.1 halg hy.2
  refine ⟨Set.finite_range_const,
    (jointDegree_pos_iff_of_finite (Set.finite_range _)).mpr (fun _ => h1), ?_⟩
  have h2' : ((minpoly ℚ y).natDegree : ℝ) ≤ jointDegree u * d := by
    apply le_trans (Nat.cast_le.mpr h2)
    rw [Nat.cast_mul]
    exact mul_le_mul (Nat.cast_le.mpr hd')
      ((Nat.cast_le.mpr (natDegree_atTuple ..)).trans hp.deg)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [heightCost, jointDegree_const_of_isAlgebraic h1]
  change _ + Arith.height y ≤ _
  linarith only [h2', h3, hh, mul_le_mul_of_nonneg_left hu hd, hd,
    Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

lemma HasBoundedHeightCost.roots [Finite κ] {x : ι → ℂ} (hx : HasBoundedHeightCost x r)
    (ha : 0 ≤ a) {y : κ → ℂ}
    (h : ∀ j, ∃ p : MvPolynomial (Option ι) ℤ, IntMvSize d a p ∧ Holds x p (y j)) :
    HasBoundedHeightCost y (4 * (4 + Nat.card ι * d + a + d * r) ^ Nat.card κ) := by
  apply HasBoundedHeightCost.of_singletons
  intro j
  obtain ⟨_, hp, hy⟩ := h j
  exact hx.root ha hp hy

lemma atTuple_pderiv_none {ι R K : Type*} [CommRing R] [Field K] [Algebra R K]
    (x : ι → K) (p : MvPolynomial (Option ι) R) :
    atTuple x (pderiv none p) = Polynomial.derivative (atTuple x p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [atTuple, Polynomial.algebraMap_apply]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p i hp =>
    rw [pderiv_mul, map_add, map_mul, map_mul, map_mul, hp, Polynomial.derivative_mul]
    suffices atTuple x (pderiv none (X (R := R) i)) =
        Polynomial.derivative (atTuple x (X (R := R) i)) by rw [this]
    cases i <;> simp [atTuple, snoc, pderiv_X]

end OAI.NumberTheory.Transcendence.Arith
