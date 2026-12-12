module

public import OAI.RingTheory.LogValuation.Basic
public import Mathlib.Algebra.Group.UniqueProds.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Finsupp.Weight

/-!
# Weighted Gauss valuations

For a log valuation `v`, `v.gauss g` is its Gauss extension to polynomials,
assigning weight `g` to the variable. `v.mvGauss g` does the same for
multivariate polynomials. More generally, `v.monoidGauss w` concerns an additive
monoid algebra (with `UniqueSums`) with weights given by an additive map.
Weights are group-valued; the coefficient-ring valuation need not be faithful.

For the univariate and multivariate versions we express the universal property:
this is the **greatest** valuation bounded by `v` on coefficients and by
the given weights on variables (`le_gauss_iff`, `le_mvGauss_iff`).

The `UniqueSums` strategy is analogous to Mathlib's
`Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors`.
-/

@[expose] public section

namespace OAI.RingTheory.LogValuation

noncomputable section

variable {A B k M Γ Δ : Type*}
  [CommRing A] [CommRing B] [Field k]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [AddCommGroup Δ] [LinearOrder Δ] [IsOrderedAddMonoid Δ]
  (v : LogValuation A Γ) {b : WithBot Γ}

section Monoid

open AddMonoidAlgebra

variable [AddCommMonoid M] (w : M →+ Γ)

namespace MonoidGauss

/-- Maximum of the weighted values of the coefficients, with empty maximum equal to bottom. -/
def weightedSup (p : AddMonoidAlgebra A M) : WithBot Γ :=
  p.coeff.support.sup fun i => v (p.coeff i) + ↑(w i)

variable {p : AddMonoidAlgebra A M}

theorem term_le (p : AddMonoidAlgebra A M) (i : M) :
    v (p.coeff i) + ↑(w i) ≤ weightedSup v w p := by
  by_cases h : i ∈ p.coeff.support
  · exact Finset.le_sup (f := fun i => v (p.coeff i) + ↑(w i)) h
  · simp [Finsupp.notMem_support_iff.mp h]

theorem exists_term_eq_weightedSup (hp : p ≠ 0) :
    ∃ i ∈ p.coeff.support, v (p.coeff i) + ↑(w i) = weightedSup v w p := by
  have hn := Finsupp.support_nonempty_iff.mpr (coeff_eq_zero.not.mpr hp)
  obtain ⟨i, hi, h⟩ := Finset.exists_mem_eq_sup _ hn (fun i => v (p.coeff i) + ↑(w i))
  exact ⟨i, hi, h.symm⟩

theorem le_of_terms (h : ∀ i, v (p.coeff i) + ↑(w i) ≤ b) :
    weightedSup v w p ≤ b :=
  Finset.sup_le fun i _ => h i

theorem weightedSup_single (i : M) (x : A) :
    weightedSup v w (single i x) = v x + ↑(w i) := by
  classical
  apply le_antisymm
  · refine le_of_terms _ _ fun j => ?_
    rw [coeff_single, Finsupp.single_apply]
    split
    · subst j; exact le_rfl
    · simp
  · simpa using term_le v w (single i x) i

theorem weightedSup_zero : weightedSup v w 0 = ⊥ := by
  simp [weightedSup]

theorem map_sum_shift_le {ι : Type*} {f : ι → A} {s : Finset ι} {g : WithBot Γ}
    (h : ∀ i ∈ s, v (f i) + g ≤ b) : v (∑ i ∈ s, f i) + g ≤ b := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine (add_le_add_left (v.map_add _ _) _).trans ?_
    rw [← max_add_add_right]
    exact max_le (h _ (Finset.mem_insert_self ..))
      (ih (fun _ hj => h _ (Finset.mem_insert_of_mem hj)))

theorem mul_term (p q : AddMonoidAlgebra A M) {i j t : M} (h : i + j = t) :
    v (p.coeff i * q.coeff j) + ↑(w t) =
      (v (p.coeff i) + ↑(w i)) + (v (q.coeff j) + ↑(w j)) := by
  rw [← h, v.map_mul, map_add, WithBot.coe_add, add_add_add_comm]

-- A coefficient witnessing multiplicativity: a degree with unique decomposition
-- into two degrees attaining the respective maxima.
theorem weightedSup_mul [UniqueSums M] (p q : AddMonoidAlgebra A M) :
    weightedSup v w (p * q) = weightedSup v w p + weightedSup v w q := by
  classical
  apply le_antisymm
  · refine le_of_terms _ _ fun t => ?_
    rw [coeff_mul]
    unfold Finsupp.sum
    refine map_sum_shift_le v fun i _ => map_sum_shift_le v fun j _ => ?_
    dsimp only
    split
    · next h =>
        rw [mul_term v w p q h]
        exact add_le_add (term_le ..) (term_le ..)
    · simp
  by_cases hb : weightedSup v w p + weightedSup v w q = ⊥
  · exact hb.le.trans bot_le
  obtain ⟨hp, hq⟩ := WithBot.add_ne_bot.mp hb
  let top (r : AddMonoidAlgebra A M) := r.coeff.support.filter
    fun i => v (r.coeff i) + ↑(w i) = weightedSup v w r
  have ne {r : AddMonoidAlgebra A M} (hr : weightedSup v w r ≠ ⊥) :
      (top r).Nonempty := by
    have hr' : r ≠ 0 := fun h => hr (h ▸ weightedSup_zero ..)
    obtain ⟨i, hi⟩ := exists_term_eq_weightedSup v w hr'
    exact ⟨i, Finset.mem_filter.mpr hi⟩
  obtain ⟨a, ha, b, hb', hu⟩ := UniqueSums.uniqueAdd_of_nonempty (ne hp) (ne hq)
  obtain ⟨haMem, haEq⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbMem, hbEq⟩ := Finset.mem_filter.mp hb'
  have he := mul_term v w p q (rfl : a + b = _)
  rw [haEq, hbEq] at he
  have hc : v ((p * q).coeff (a + b)) = v (p.coeff a * q.coeff b) := by
    simp only [coeff_mul, Finsupp.sum]
    rw [← Finset.sum_product']
    refine (v.map_sum_eq_of_lt (j := (a, b)) (Finset.mem_product.mpr ⟨haMem, hbMem⟩) ?_).trans ?_
    · rintro ⟨i, j⟩ hij hne
      dsimp only
      rw [ite_eq_left rfl]
      apply (WithBot.add_lt_add_iff_right (WithBot.coe_ne_bot (a := w (a + b)))).mp
      rw [he]
      split
      · next h =>
          rw [mul_term v w p q h]
          rcases (term_le v w p i).lt_or_eq with hlt | hi
          · exact lt_of_le_of_lt (add_le_add_right (term_le v w q j) _)
              (WithBot.add_lt_add_right hq hlt)
          rw [hi]
          rcases (term_le v w q j).lt_or_eq with hlt | hj
          · exact WithBot.add_lt_add_left hp hlt
          obtain ⟨iMem, jMem⟩ := Finset.mem_product.mp hij
          obtain ⟨h₁, h₂⟩ := hu
            (Finset.mem_filter.mpr ⟨iMem, hi⟩) (Finset.mem_filter.mpr ⟨jMem, hj⟩) h
          exact (hne (Prod.ext h₁ h₂)).elim
      · rw [v.map_zero, WithBot.bot_add]
        exact bot_lt_iff_ne_bot.mpr hb
    · simp
  rw [← he, ← hc]
  exact term_le ..

end MonoidGauss

open MonoidGauss

variable [UniqueSums M] {p : AddMonoidAlgebra A M}

/-- Weighted Gauss valuation on an additive monoid algebra. -/
def monoidGauss : LogValuation (AddMonoidAlgebra A M) Γ where
  toFun := weightedSup v w
  map_zero' := weightedSup_zero ..
  map_one' := by rw [one_def, weightedSup_single]; simp
  map_add' p q := by
    refine le_of_terms _ _ fun i => ?_
    rw [coeff_add, Finsupp.add_apply]
    refine (add_le_add_left (v.map_add _ _) _).trans ?_
    rw [← max_add_add_right]
    exact max_le_max (term_le ..) (term_le ..)
  map_mul' := weightedSup_mul v w

theorem monoidGauss_apply (p : AddMonoidAlgebra A M) :
    v.monoidGauss w p = p.coeff.support.sup (fun i => v (p.coeff i) + ↑(w i)) := rfl

@[simp]
theorem monoidGauss_single (i : M) (x : A) :
    v.monoidGauss w (single i x) = v x + ↑(w i) :=
  weightedSup_single ..

theorem le_monoidGauss (p : AddMonoidAlgebra A M) (i : M) :
    v (p.coeff i) + ↑(w i) ≤ v.monoidGauss w p :=
  term_le ..

theorem monoidGauss_le_iff :
    v.monoidGauss w p ≤ b ↔ ∀ i, v (p.coeff i) + ↑(w i) ≤ b :=
  ⟨fun h i => (v.le_monoidGauss w p i).trans h, le_of_terms v w⟩

theorem exists_mem_eq_monoidGauss (hp : p ≠ 0) :
    ∃ i ∈ p.coeff.support, v (p.coeff i) + ↑(w i) = v.monoidGauss w p :=
  exists_term_eq_weightedSup v w hp

theorem exists_eq_monoidGauss (p : AddMonoidAlgebra A M) :
    ∃ i, v (p.coeff i) + ↑(w i) = v.monoidGauss w p := by
  by_cases hp : p = 0
  · exact ⟨0, by simp [hp]⟩
  obtain ⟨i, _, h⟩ := v.exists_mem_eq_monoidGauss w hp
  exact ⟨i, h⟩

theorem monoidGauss_lt_iff :
    v.monoidGauss w p < b ↔ ∀ i, v (p.coeff i) + ↑(w i) < b := by
  refine ⟨fun h i => (v.le_monoidGauss w p i).trans_lt h, fun h => ?_⟩
  obtain ⟨i, hi⟩ := v.exists_eq_monoidGauss w p
  exact hi.symm.trans_lt (h i)

instance [v.Faithful] : (v.monoidGauss w).Faithful where
  eq_bot_iff' {p} := by
    refine ⟨fun h => ?_, by rintro rfl; simp⟩
    by_contra hp
    obtain ⟨i, hi, he⟩ := v.exists_mem_eq_monoidGauss w hp
    exact WithBot.add_ne_bot.mpr ⟨v.ne_bot (Finsupp.mem_support_iff.mp hi),
      WithBot.coe_ne_bot⟩ (he.trans h)

theorem map_monoidGauss' (f : Γ →+o Δ) (w' : M →+ Δ) (hw : ∀ i, f (w i) = w' i) :
    (v.monoidGauss w).map f = (v.map f).monoidGauss w' := by
  ext p
  rw [map_apply]
  apply le_antisymm
  · obtain ⟨i, hi⟩ := v.exists_eq_monoidGauss w p
    rw [← hi, WithBot.map_add, WithBot.map_coe, hw, ← map_apply]
    exact le_monoidGauss ..
  · rw [monoidGauss_le_iff]
    intro i
    rw [map_apply, ← hw, ← WithBot.map_coe, ← WithBot.map_add]
    exact (OrderHomClass.monotone f).withBot_map (le_monoidGauss ..)

end Monoid

section Polynomial

open Polynomial

variable (g : Γ) {p : A[X]}

/-- Weighted Gauss valuation for univariate polynomials. -/
def gauss : LogValuation A[X] Γ :=
  (v.monoidGauss (multiplesHom Γ g)).comap (toFinsuppIso A).toRingHom

theorem gauss_apply (p : A[X]) :
    v.gauss g p = p.support.sup fun i => v (p.coeff i) + ↑(i • g) := rfl

@[simp]
theorem gauss_monomial (i : ℕ) (x : A) :
    v.gauss g (monomial i x) = v x + ↑(i • g) :=
  v.monoidGauss_single (multiplesHom Γ g) i x

@[simp]
theorem gauss_C (x : A) : v.gauss g (C x) = v x := by
  simpa using v.gauss_monomial g 0 x

@[simp]
theorem gauss_X : v.gauss g X = ↑g := by
  simpa only [← C_mul_X_pow_eq_monomial, _root_.map_one, one_mul, pow_one,
    one_smul, v.map_one, zero_add] using v.gauss_monomial g 1 1

@[simp]
theorem comap_gauss_C : (v.gauss g).comap C = v :=
  LogValuation.ext fun x => v.gauss_C g x

theorem le_gauss (p : A[X]) (i : ℕ) :
    v (p.coeff i) + ↑(i • g) ≤ v.gauss g p :=
  v.le_monoidGauss (multiplesHom Γ g) p.toFinsupp i

theorem gauss_le_iff :
    v.gauss g p ≤ b ↔ ∀ i : ℕ, v (p.coeff i) + ↑(i • g) ≤ b :=
  v.monoidGauss_le_iff (multiplesHom Γ g) (p := p.toFinsupp)

theorem gauss_lt_iff :
    v.gauss g p < b ↔ ∀ i : ℕ, v (p.coeff i) + ↑(i • g) < b :=
  v.monoidGauss_lt_iff (multiplesHom Γ g) (p := p.toFinsupp)

theorem exists_mem_eq_gauss (hp : p ≠ 0) :
    ∃ i ∈ p.support, v (p.coeff i) + ↑(i • g) = v.gauss g p :=
  v.exists_mem_eq_monoidGauss (multiplesHom Γ g) (p := p.toFinsupp)
    (by simpa using hp)

theorem exists_eq_gauss (p : A[X]) :
    ∃ i : ℕ, v (p.coeff i) + ↑(i • g) = v.gauss g p :=
  v.exists_eq_monoidGauss (multiplesHom Γ g) p.toFinsupp

instance [v.Faithful] : (v.gauss g).Faithful :=
  (v.monoidGauss (multiplesHom Γ g)).faithful_comap _ (toFinsuppIso A).injective

instance [Algebra k A] [v.Trivial k] : (v.gauss g).Trivial k where
  eq_zero' x hx := by
    change v.gauss g (C (algebraMap k A x)) = 0
    rw [gauss_C, v.trivial hx]

/-- The Gauss valuation is greatest among extensions respecting given bounds. -/
theorem le_gauss_iff {w : LogValuation A[X] Γ} :
    w ≤ v.gauss g ↔ w.comap C ≤ v ∧ w X ≤ ↑g := by
  constructor
  · intro h
    exact ⟨fun x => (h (C x)).trans_eq (gauss_C ..), (h X).trans_eq (gauss_X ..)⟩
  · rintro ⟨hc, hx⟩ p
    conv_lhs => rw [← sum_monomial_eq p]
    rw [sum]
    refine w.map_sum_le fun i _ => le_trans ?_ (v.le_gauss g p i)
    rw [← C_mul_X_pow_eq_monomial, w.map_mul, w.map_pow, WithBot.coe_nsmul]
    exact add_le_add (hc _) (nsmul_le_nsmul_right hx _)

theorem gauss_mono {v w : LogValuation A Γ} {g h : Γ} (hvw : v ≤ w) (hgh : g ≤ h) :
    v.gauss g ≤ w.gauss h := by
  rw [le_gauss_iff, comap_gauss_C, gauss_X]
  exact ⟨hvw, WithBot.coe_le_coe.mpr hgh⟩

theorem map_gauss (f : Γ →+o Δ) : (v.gauss g).map f = (v.map f).gauss (f g) := by
  have h := v.map_monoidGauss' (multiplesHom Γ g) f (multiplesHom Δ (f g))
    (fun i => map_nsmul f i g)
  unfold gauss
  rw [← map_comap, h]

theorem gauss_map (f : B →+* A) (p : B[X]) :
    v.gauss g (p.map f) = (v.comap f).gauss g p := by
  apply le_antisymm
  · rw [gauss_le_iff]
    intro i
    rw [coeff_map]
    exact (v.comap f).le_gauss g p i
  · rw [gauss_le_iff]
    intro i
    rw [comap_apply, ← coeff_map]
    exact v.le_gauss g (p.map f) i

theorem aeval_le_gauss [Algebra A B] {w : LogValuation B Γ}
    (h : w.comap (algebraMap A B) ≤ v) {x : B} (hx : w x ≤ ↑g) (p : A[X]) :
    w (aeval x p) ≤ v.gauss g p := by
  have e : w.comap (aeval (R := A) x).toRingHom ≤ v.gauss g := by
    rw [le_gauss_iff]
    refine ⟨fun y => ?_, ?_⟩
    · simpa using h y
    · simpa using hx
  exact e p

end Polynomial

section MvPolynomial

open MvPolynomial

variable {σ : Type*} (g : σ → Γ) {p : MvPolynomial σ A}

/-- Weighted Gauss valuation for multivariate polynomials. -/
def mvGauss : LogValuation (MvPolynomial σ A) Γ :=
  v.monoidGauss (Finsupp.weight g)

theorem mvGauss_apply (p : MvPolynomial σ A) :
    v.mvGauss g p = p.support.sup fun i => v (p.coeff i) + ↑(Finsupp.weight g i) := rfl

@[simp]
theorem mvGauss_monomial (i : σ →₀ ℕ) (x : A) :
    v.mvGauss g (monomial i x) = v x + ↑(Finsupp.weight g i) :=
  v.monoidGauss_single (Finsupp.weight g) i x

@[simp]
theorem mvGauss_C (x : A) : v.mvGauss g (C x) = v x := by
  simpa using v.mvGauss_monomial g 0 x

@[simp]
theorem mvGauss_X (i : σ) : v.mvGauss g (X i) = ↑(g i) := by
  rw [X, mvGauss_monomial, Finsupp.weight_single, one_smul, v.map_one, zero_add]

@[simp]
theorem comap_mvGauss_C : (v.mvGauss g).comap C = v :=
  LogValuation.ext fun x => v.mvGauss_C g x

theorem le_mvGauss (p : MvPolynomial σ A) (i : σ →₀ ℕ) :
    v (p.coeff i) + ↑(Finsupp.weight g i) ≤ v.mvGauss g p :=
  v.le_monoidGauss (Finsupp.weight g) p i

theorem mvGauss_le_iff :
    v.mvGauss g p ≤ b ↔ ∀ i : σ →₀ ℕ, v (p.coeff i) + ↑(Finsupp.weight g i) ≤ b :=
  v.monoidGauss_le_iff (Finsupp.weight g) (p := p)

theorem mvGauss_lt_iff :
    v.mvGauss g p < b ↔ ∀ i : σ →₀ ℕ, v (p.coeff i) + ↑(Finsupp.weight g i) < b :=
  v.monoidGauss_lt_iff (Finsupp.weight g) (p := p)

theorem exists_mem_eq_mvGauss (hp : p ≠ 0) :
    ∃ i ∈ p.support, v (p.coeff i) + ↑(Finsupp.weight g i) = v.mvGauss g p :=
  v.exists_mem_eq_monoidGauss (Finsupp.weight g) (p := p) hp

theorem exists_eq_mvGauss (p : MvPolynomial σ A) :
    ∃ i : σ →₀ ℕ, v (p.coeff i) + ↑(Finsupp.weight g i) = v.mvGauss g p :=
  v.exists_eq_monoidGauss (Finsupp.weight g) p

instance [v.Faithful] : (v.mvGauss g).Faithful :=
  inferInstanceAs (v.monoidGauss (M := σ →₀ ℕ) (Finsupp.weight g)).Faithful

instance [Algebra k A] [v.Trivial k] : (v.mvGauss g).Trivial k where
  eq_zero' x hx := by
    change v.mvGauss g (C (algebraMap k A x)) = 0
    rw [mvGauss_C, v.trivial hx]

/-- The Gauss valuation is greatest among extensions respecting given bounds. -/
theorem le_mvGauss_iff {w : LogValuation (MvPolynomial σ A) Γ} :
    w ≤ v.mvGauss g ↔ w.comap C ≤ v ∧ ∀ i, w (X i) ≤ ↑(g i) := by
  constructor
  · intro h
    exact ⟨fun x => (h (C x)).trans_eq (mvGauss_C ..), fun i => (h (X i)).trans_eq (mvGauss_X ..)⟩
  · rintro ⟨hc, hx⟩ p
    conv_lhs => rw [as_sum p]
    refine w.map_sum_le fun i _ => le_trans ?_ (v.le_mvGauss g p i)
    rw [monomial_eq, w.map_mul]
    refine add_le_add (hc _) ?_
    rw [Finsupp.prod, w.map_prod, Finsupp.weight_apply, Finsupp.sum]
    generalize i.support = s
    classical
    induction s using Finset.induction with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, w.map_pow,
        WithBot.coe_add, WithBot.coe_nsmul]
      exact add_le_add (nsmul_le_nsmul_right (hx j) _) ih

theorem mvGauss_mono {v w : LogValuation A Γ} {g h : σ → Γ} (hvw : v ≤ w) (hgh : g ≤ h) :
    v.mvGauss g ≤ w.mvGauss h := by
  rw [le_mvGauss_iff, comap_mvGauss_C]
  refine ⟨hvw, fun i => ?_⟩
  rw [mvGauss_X]
  exact WithBot.coe_le_coe.mpr (hgh i)

theorem map_mvGauss (f : Γ →+o Δ) : (v.mvGauss g).map f = (v.map f).mvGauss (f ∘ g) := by
  refine v.map_monoidGauss' (M := σ →₀ ℕ) (Finsupp.weight g) f
    (Finsupp.weight (f ∘ g)) fun i => ?_
  change f (Finsupp.weight g i) = Finsupp.weight (f ∘ g) i
  simp [Finsupp.weight_apply, Finsupp.sum]

theorem mvGauss_map (f : B →+* A) (p : MvPolynomial σ B) :
    v.mvGauss g (MvPolynomial.map f p) = (v.comap f).mvGauss g p := by
  apply le_antisymm
  · rw [mvGauss_le_iff]
    intro i
    rw [coeff_map]
    exact (v.comap f).le_mvGauss g p i
  · rw [mvGauss_le_iff]
    intro i
    rw [comap_apply, ← coeff_map]
    exact v.le_mvGauss g (MvPolynomial.map f p) i

theorem aeval_le_mvGauss [Algebra A B] {w : LogValuation B Γ}
    (h : w.comap (algebraMap A B) ≤ v) {x : σ → B}
    (hx : ∀ i, w (x i) ≤ ↑(g i)) (p : MvPolynomial σ A) :
    w (aeval x p) ≤ v.mvGauss g p := by
  have e : w.comap (aeval (R := A) x).toRingHom ≤ v.mvGauss g := by
    rw [le_mvGauss_iff]
    refine ⟨fun y => ?_, ?_⟩
    · simpa using h y
    · simpa using hx
  exact e p

end MvPolynomial

end

end OAI.RingTheory.LogValuation
