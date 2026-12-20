module

public import OAI.RingTheory.LogValuation.AssociatedGraded
public import OAI.RingTheory.Grading.Independence

/-!
# Independence in associated graded rings

We relate linear independence of symbols with orthogonality, and lift independence
through coarsenings and back to the ring. This file requires no finite type assumptions.

* `LogValuation.map_sum_eq_sup`: orthogonality from linearly independent symbols
* `LogValuation.linearIndependent_principalSymbol_iff`: a converse
* `LogValuation.algebraicIndependent_of_principalSymbol`: lifting algebraic independence
* `LogValuation.algebraicIndependent_principalSymbol_map`: stability under coarsening
-/

@[expose] public section

open Function Set

open OAI.RingTheory.Dimension

namespace OAI.RingTheory.LogValuation

variable {A Γ Δ ι : Type*} [CommRing A]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [AddCommGroup Δ] [LinearOrder Δ] [IsOrderedAddMonoid Δ]

variable (v : LogValuation A Γ)

/-- Orthogonality in values whenever the symbols are termwise multiples of a
linearly independent family. The terms themselves need not be aligned. -/
lemma map_sum_eq_sup_of_linearIndependent
    {R : Type*} [Ring R] [Module R v.AssociatedGraded] {x : ι → v.AssociatedGraded}
    (hx : LinearIndependent R x) {y : ι → A} {s : Finset ι}
    (hy : ∀ i ∈ s, ∃ c : R, v.principalSymbol (y i) = c • x i) :
    v (∑ i ∈ s, y i) = s.sup (fun i => v (y i)) := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  generalize h : s.sup (fun i => v (y i)) = d
  have hd : ∀ i ∈ s, v (y i) ≤ d := Finset.sup_le_iff.mp h.le
  induction d with
  | bot => exact bot_unique (v.map_sum_le hd)
  | coe g =>
    obtain ⟨j, hj, he⟩ := s.exists_mem_eq_sup hs (fun i => v (y i))
    have hjg : v (y j) = ↑g := he.symm.trans h
    have hc : ∀ i ∈ s, ∃ c : R, v.initialForm g (y i) = c • x i := by
      intro i hi
      rw [v.initialForm_eq_if]
      split
      · exact hy i hi
      · exact ⟨0, (zero_smul _ _).symm⟩
    choose! c hc using hc
    rw [← v.initialForm_sum_ne_zero hd, Finset.sum_congr rfl hc]
    intro hzero
    apply v.initialForm_ne_zero.mpr hjg
    rw [hc j hj, linearIndependent_iff'.mp hx s c hzero j hj, zero_smul]

lemma proj_principalSymbol (d : Γ) (x : A) :
    v.grading.proj d (v.principalSymbol x) = v.initialForm d x := by
  by_cases h : v.value x = d
  · rw [← h, (v.hasDegree_principalSymbol x).proj_eq, v.initialForm_value]
  · rw [(v.hasDegree_principalSymbol x).proj_eq_zero h]
    exact (v.initialForm_eq_zero.mpr (fun e => h (v.value_eq e))).symm

lemma principalSymbol_eq_zero_of_sum_eq_zero {s : Finset ι} {y : ι → A}
    (hv : v (∑ i ∈ s, y i) = s.sup (fun i => v (y i)))
    (hs : ∑ i ∈ s, v.principalSymbol (y i) = 0) :
    ∀ i ∈ s, v.principalSymbol (y i) = 0 := by
  generalize h : s.sup (fun i => v (y i)) = d at hv
  have hd : ∀ i ∈ s, v (y i) ≤ d := Finset.sup_le_iff.mp h.le
  induction d with
  | bot => exact fun i hi => v.principalSymbol_eq_zero.mpr (bot_unique (hd i hi))
  | coe g =>
    exfalso
    replace hs := congrArg (v.grading.proj g) hs
    simp only [map_sum, v.proj_principalSymbol, map_zero] at hs
    exact (v.initialForm_sum_ne_zero hd).mpr hv hs

variable {k : Type*} [Field k] [Algebra k A] [v.Trivial k] {x : ι → A}

lemma ne_bot_of_linearIndependent_principalSymbol (hx : LinearIndependent k (v.principalSymbol ∘ x)) (i : ι) :
    v (x i) ≠ ⊥ :=
  v.principalSymbol_eq_zero.not.mp (hx.ne_zero i)

lemma map_sum_eq_sup (hx : LinearIndependent k (v.principalSymbol ∘ x)) (s : Finset ι) (c : ι → k) :
    v (∑ i ∈ s, c i • x i) = s.sup (fun i => v (c i • x i)) :=
  v.map_sum_eq_sup_of_linearIndependent hx fun i _ => ⟨c i, v.principalSymbol_smul _ _⟩

lemma linearIndependent_principalSymbol_iff :
    LinearIndependent k (v.principalSymbol ∘ x) ↔ (∀ i, v (x i) ≠ ⊥) ∧
      ∀ (s : Finset ι) (c : ι → k),
        v (∑ i ∈ s, c i • x i) = s.sup (fun i => v (c i • x i)) := by
  refine ⟨fun hx => ⟨v.ne_bot_of_linearIndependent_principalSymbol hx, v.map_sum_eq_sup hx⟩, ?_⟩
  rintro ⟨hn, h⟩
  rw [linearIndependent_iff']
  intro s c hs i hi
  simp only [comp_apply, ← v.principalSymbol_smul] at hs
  have hz := v.principalSymbol_eq_zero.mp (v.principalSymbol_eq_zero_of_sum_eq_zero (h s c) hs i hi)
  by_contra hci
  exact hn i ((v.map_smul hci _).symm.trans hz)

lemma linearIndependent_of_principalSymbol (hx : LinearIndependent k (v.principalSymbol ∘ x)) :
    LinearIndependent k x := by
  rw [linearIndependent_iff']
  intro s c hs i hi
  have h := v.map_sum_eq_sup hx s c
  rw [hs, v.map_zero] at h
  have hz : v (c i • x i) = ⊥ := bot_unique (Finset.sup_le_iff.mp h.ge i hi)
  by_contra hci
  exact v.ne_bot_of_linearIndependent_principalSymbol hx i ((v.map_smul hci _).symm.trans hz)

lemma linearIndependent_principalSymbol_coarser (w : LogValuation A Δ) [w.Trivial k]
    (h : ∀ a b, v a ≤ v b → w a ≤ w b)
    (hn : ∀ a, v a ≠ ⊥ → w a ≠ ⊥)
    (hx : LinearIndependent k (v.principalSymbol ∘ x)) :
    LinearIndependent k (w.principalSymbol ∘ x) := by
  rw [w.linearIndependent_principalSymbol_iff]
  refine ⟨fun i => hn _ (v.ne_bot_of_linearIndependent_principalSymbol hx i), fun s c => ?_⟩
  apply le_antisymm (w.map_sum_le (Finset.sup_le_iff.mp le_rfl))
  exact Finset.sup_le fun i hi => h _ _ (Finset.sup_le_iff.mp (v.map_sum_eq_sup hx s c).ge i hi)

lemma linearIndependent_principalSymbol_map (φ : Γ →+o Δ) (hx : LinearIndependent k (v.principalSymbol ∘ x)) :
    LinearIndependent k ((v.map φ).principalSymbol ∘ x) :=
  v.linearIndependent_principalSymbol_coarser _
    (fun _ _ h => (OrderHomClass.monotone φ).withBot_map h)
    (fun _ => WithBot.map_eq_bot_iff.not.mpr) hx

lemma algebraicIndependent_principalSymbol_iff :
    AlgebraicIndependent k (v.principalSymbol ∘ x) ↔
      LinearIndependent k (v.principalSymbol ∘ monomialProduct x) := by
  rw [algebraicIndependent_iff_linearIndependent_monomialProduct,
    show v.principalSymbol ∘ monomialProduct x = monomialProduct (v.principalSymbol ∘ x) from
      funext (map_monomialProduct _ _)]

lemma algebraicIndependent_of_principalSymbol (hx : AlgebraicIndependent k (v.principalSymbol ∘ x)) :
    AlgebraicIndependent k x :=
  algebraicIndependent_iff_linearIndependent_monomialProduct.mpr
    (v.linearIndependent_of_principalSymbol (v.algebraicIndependent_principalSymbol_iff.mp hx))

lemma algebraicIndependent_principalSymbol_coarser (w : LogValuation A Δ) [w.Trivial k]
    (h : ∀ a b, v a ≤ v b → w a ≤ w b)
    (hn : ∀ a, v a ≠ ⊥ → w a ≠ ⊥)
    (hx : AlgebraicIndependent k (v.principalSymbol ∘ x)) :
    AlgebraicIndependent k (w.principalSymbol ∘ x) := by
  rw [algebraicIndependent_principalSymbol_iff] at hx ⊢
  exact v.linearIndependent_principalSymbol_coarser w h hn hx

lemma algebraicIndependent_principalSymbol_map (φ : Γ →+o Δ)
    (hx : AlgebraicIndependent k (v.principalSymbol ∘ x)) :
    AlgebraicIndependent k ((v.map φ).principalSymbol ∘ x) := by
  rw [algebraicIndependent_principalSymbol_iff] at hx ⊢
  exact v.linearIndependent_principalSymbol_map φ hx

lemma map_monomialProduct_eq_weight {g : ι → Γ} (h : ∀ i, v (x i) = ↑(g i)) (d : ι →₀ ℕ) :
    v (monomialProduct x d) = ↑(Finsupp.weight g d) := by
  rw [monomialProduct_def, v.map_prod, Finsupp.weight_apply, Finsupp.sum, WithBot.coe_sum]
  simp only [v.map_pow, h, WithBot.coe_nsmul]

lemma ne_bot_of_algebraicIndependent_principalSymbol
    (hx : AlgebraicIndependent k (v.principalSymbol ∘ x)) (i : ι) :
    v (x i) ≠ ⊥ :=
  v.ne_bot_of_linearIndependent_principalSymbol hx.linearIndependent i

open MvPolynomial

/-- With algebraically independent symbols, polynomial values are given by the Gauss rule. -/
lemma mv_aeval_eq_sup (hx : AlgebraicIndependent k (v.principalSymbol ∘ x)) (p : MvPolynomial ι k) :
    v (aeval x p) = p.support.sup (fun d => ↑(Finsupp.weight (v.value ∘ x) d)) := by
  conv_lhs => rw [p.as_sum, map_sum]
  simp only [aeval_monomial, ← Algebra.smul_def]
  refine (v.map_sum_eq_sup (v.algebraicIndependent_principalSymbol_iff.mp hx)
    p.support (fun d => p.coeff d)).trans ?_
  refine Finset.sup_congr rfl fun d hd => ?_
  rw [v.map_smul (mem_support_iff.mp hd)]
  exact v.map_monomialProduct_eq_weight
    (fun i => v.eq_value_of_ne_bot (v.ne_bot_of_algebraicIndependent_principalSymbol hx i)) d

lemma algebraicIndependent_principalSymbol_of_mv_aeval {g : ι → Γ}
    (h : ∀ p : MvPolynomial ι k, v (aeval x p) =
      p.support.sup (fun d => ↑(Finsupp.weight g d))) :
    AlgebraicIndependent k (v.principalSymbol ∘ x) := by
  classical
  have hmon (d : ι →₀ ℕ) : v (monomialProduct x d) = ↑(Finsupp.weight g d) := by
    simpa only [aeval_monomial, map_one, one_mul, support_monomial, ite_eq_right one_ne_zero,
      Finset.sup_singleton, monomialProduct] using h (monomial d 1)
  rw [v.algebraicIndependent_principalSymbol_iff, v.linearIndependent_principalSymbol_iff]
  constructor
  · intro d
    rw [hmon]
    exact WithBot.coe_ne_bot
  intro s c
  apply le_antisymm (v.map_sum_le (Finset.sup_le_iff.mp le_rfl))
  rw [Finset.sup_le_iff]
  intro d hd
  by_cases hc : c d = 0
  · simp [hc]
  rw [v.map_smul hc, hmon]
  let p := ∑ i ∈ s, monomial i (c i)
  rw [show ∑ i ∈ s, c i • monomialProduct x i = aeval x p from by
    simp only [p, map_sum, aeval_monomial, ← Algebra.smul_def, monomialProduct]]
  rw [h]
  have : d ∈ p.support := by simpa [p, coeff_sum, coeff_monomial, hd] using hc
  exact Finset.le_sup (f := fun d => (Finsupp.weight g d : WithBot Γ)) this

variable (k) in
lemma algebraicIndependent_principalSymbol_of_linearIndependent
    (hx : LinearIndependent ℤ (v.value ∘ x)) :
    AlgebraicIndependent k (v.principalSymbol ∘ x) := by
  refine v.grading.algebraicIndependent k (fun i => v.hasDegree_principalSymbol _) ?_ hx
  intro i hi
  apply hx.ne_zero i
  simp [value, v.principalSymbol_eq_zero.mp hi]

variable (k) in
lemma algebraicIndependent_of_linearIndependent_value
    (hx : LinearIndependent ℤ (v.value ∘ x)) :
    AlgebraicIndependent k x :=
  v.algebraicIndependent_of_principalSymbol (v.algebraicIndependent_principalSymbol_of_linearIndependent k hx)

end OAI.RingTheory.LogValuation
