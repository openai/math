module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Groebner.Hilbert
import OAI.NumberTheory.Transcendence.Shared.AffineDimension
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Degree bounds for sparse elimination

For an irreducible variety of dimension `s` in affine space of dimension
`a`, cut out by equations of degree at most `D ≥ 1`, its degree times `D^s`
is bounded by `D^a`.

The bound follows by successive hypersurface sections. The principal ideal
theorem bounds the dimension from below, and a comparison of Hilbert
functions bounds the dimension and degree from above. A second comparison
controls the degree of a rational image by adjoining the source
coordinates to the image coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Groebner

namespace ImageDegree

open Filter

section
open Polynomial

variable {p q : ℚ[X]}

private lemma cut_coeff {D : ℚ}
    (hq : p.natDegree = q.natDegree + 1)
    (he : ∀ᶠ n : ℕ in atTop, q.eval (n : ℚ) ≤ p.eval (n+D) - p.eval (n : ℚ)) :
    projectiveDegree q ≤ projectiveDegree p * D := by
  have h := Growth.compare_coeff (p := q) (q := taylor D p - p) le_rfl (by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_sub, sub_eq_zero]
    rcases (show p.natDegree ≤ i by omega).eq_or_lt with rfl|hlt
    · exact coeff_taylor_natDegree _ _
    · rw [coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_taylor]), coeff_eq_zero_of_natDegree_lt hlt])
    (by simpa only [eval_sub, taylor_eval] using he)
  rw [coeff_sub, taylor_coeff,
    eq_X_add_C_of_natDegree_le_one ((natDegree_hasseDeriv_le p q.natDegree).trans (by omega)),
    eval_add, eval_mul, eval_X, eval_C, eval_C, hasseDeriv_coeff, hasseDeriv_coeff, add_comm 1] at h
  simp at h
  rw [projectiveDegree, projectiveDegree, leadingCoeff, leadingCoeff, hq,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans_eq (by ring)

end

open MvPolynomial

variable {σ τ K A B : Type} [Finite σ] [Finite τ] [Field K]
  [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
  {x : σ → A} {y : τ → B} {p q : Polynomial ℚ} {D : ℕ}

omit [Finite σ] in
private lemma map_products (f : A →ₐ[K] B) (n : ℕ) :
    (productsLe K x n).map f.toLinearMap = productsLe K (⇑f ∘ x) n := by
  simp [productsLe, Submodule.map_pow, Submodule.map_span, Set.range_comp, Set.image_insert_eq]

omit [Finite σ] in
private lemma hilbert_map_of_injective (f : A →ₐ[K] B) (hf : Function.Injective f) (n : ℕ) :
    hilbert K (⇑f ∘ x) n = hilbert K x n := by
  rw [hilbert, hilbert, ← map_products]
  exact (Submodule.equivMapOfInjective f.toLinearMap hf _).finrank_eq.symm

private lemma hilbert_map_le (f : A →ₐ[K] B) (n : ℕ) :
    hilbert K (⇑f ∘ x) n ≤ hilbert K x n := by
  rw [hilbert, hilbert, ← map_products]
  exact Submodule.finrank_map_le ..

omit [Finite σ] in
private lemma hilbert_mono {x' : τ → A} (h : Set.range x ⊆ Set.range x') (n : ℕ) :
    hilbert K x n ≤ hilbert K x' n :=
  Submodule.finrank_mono (show productsLe K x n ≤ productsLe K x' n from
    pow_le_pow_left' (Submodule.span_mono (Set.insert_subset_insert h)) _)

private lemma cut_hilbert [IsDomain A] (f : A →ₐ[K] B) {a : A} (ha : a ∈ productsLe K x D)
    (hne : a ≠ 0) (h0 : f a = 0) (n : ℕ) :
    hilbert K (⇑f ∘ x) n + hilbert K x n ≤ hilbert K x (n+D) := by
  let g := f.toLinearMap.domRestrict (productsLe K x (n+D))
  unfold hilbert
  rw [← g.finrank_range_add_finrank_ker]
  apply add_le_add
  · rw [LinearMap.range_domRestrict, map_products]
    apply Submodule.finrank_mono
    rintro z hz
    simpa [productsLe, pow_add] using Submodule.mul_mem_mul hz (one_productsLe K (⇑f ∘ x) D)
  · let l : productsLe K x n →ₗ[K] productsLe K x (n+D) :=
      (LinearMap.mulLeft K a).restrict (fun z hz => by
        simpa [productsLe, add_comm n, pow_add] using Submodule.mul_mem_mul ha hz)
    let i := l.codRestrict g.ker (fun z => by
      change f (a * z.val) = 0
      rw [map_mul, h0, zero_mul])
    exact i.finrank_le_finrank_of_injective fun _ _ e =>
      Subtype.ext (mul_left_cancel₀ hne (congrArg (Subtype.val ∘ Subtype.val) e))

private lemma coeff_pos [Nontrivial A] (hp : IsHilbertPoly K x p) :
    0 < p.coeff p.natDegree := by
  obtain ⟨e, he, h⟩ := hp.degree_pos
  have : 0 < projectiveDegree p := by rw [h]; positivity
  exact pos_of_mul_pos_right this (Nat.cast_nonneg _)

omit [Finite σ] in
private lemma cut [Nontrivial B] (hp : IsHilbertPoly K x p) (hq : IsHilbertPoly K y q)
    (he : ∀ n, hilbert K y n + hilbert K x n ≤ hilbert K x (n+D)) :
    q.natDegree < p.natDegree ∧
    (p.natDegree = q.natDegree + 1 → projectiveDegree q ≤ projectiveDegree p * D) := by
  have h : ∀ᶠ n : ℕ in atTop, q.eval (n : ℚ) ≤ p.eval (↑n + ↑D : ℚ) - p.eval (n : ℚ) := by
    filter_upwards [hq, hp, (tendsto_add_atTop_nat D).eventually hp] with n h1 h2 h3
    rw [h1, h2, ← Nat.cast_add, h3, le_sub_iff_add_le]
    exact_mod_cast he n
  refine ⟨?_, fun hd => cut_coeff hd h⟩
  by_contra! hle
  have g := (coeff_pos hq).trans_le (Growth.compare_coeff (q := Polynomial.taylor (D : ℚ) p - p) le_rfl
    ((Polynomial.natDegree_sub_le ..).trans (by simpa using hle)) (by simpa [Polynomial.taylor_eval] using h))
  rw [Polynomial.coeff_sub] at g
  rcases hle.eq_or_lt with h|h
  · rw [← h, Polynomial.coeff_taylor_natDegree, Polynomial.leadingCoeff, sub_self] at g
    exact lt_irrefl _ g
  simp [Polynomial.coeff_eq_zero_of_natDegree_lt, h] at g

omit [Finite τ] in
private lemma dom [Nontrivial A] (hp : IsHilbertPoly K x p) (hq : IsHilbertPoly K y q)
    (he : ∀ n, hilbert K x n ≤ hilbert K y n) :
    p.natDegree ≤ q.natDegree ∧
    (p.natDegree = q.natDegree → projectiveDegree p ≤ projectiveDegree q) := by
  have h : ∀ᶠ n : ℕ in atTop, p.eval (n : ℚ) ≤ q.eval (n : ℚ) := by
    filter_upwards [hp, hq] with n h1 h2
    exact h1.trans_le ((Nat.cast_le.mpr (he n)).trans_eq h2.symm)
  refine ⟨Growth.compare_degree le_rfl (coeff_pos hp) h, fun hd => ?_⟩
  unfold projectiveDegree Polynomial.leadingCoeff
  rw [hd]
  exact mul_le_mul_of_nonneg_left (Growth.compare_coeff hd.le le_rfl h) (Nat.cast_nonneg _)

omit [Finite σ] in
private lemma gen_iff :
    Algebra.adjoin K (Set.range x) = ⊤ ↔ Function.Surjective (aeval x : MvPolynomial σ K →ₐ[K] A) := by
  rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top]

private lemma ft (hx : Algebra.adjoin K (Set.range x) = ⊤) : Algebra.FiniteType K A :=
  Algebra.FiniteType.of_surjective _ (gen_iff.mp hx)

private lemma dim [IsDomain A] (hx : Algebra.adjoin K (Set.range x) = ⊤) (hp : IsHilbertPoly K x p) :
    ringKrullDim A = p.natDegree := by
  have := ft hx
  have h := hp.trdeg_eq
  rw [hx, Subalgebra.topEquiv.trdeg_eq] at h
  rw [Algebra.FiniteType.ringKrullDim_eq_trdeg K, h]
  simp

private lemma coheight (P : PrimeSpectrum A) :
    (Order.coheight P : WithBot ℕ∞) = ringKrullDim (A ⧸ P.asIdeal) := by
  rw [Order.coheight_eq_krullDim_Ici]
  exact Order.krullDim_eq_of_orderIso P.asIdeal.primeSpectrumQuotientOrderIsoZeroLocus.symm

private lemma section_degree [IsDomain A] (hx : Algebra.adjoin K (Set.range x) = ⊤)
    (hp : IsHilbertPoly K x p)
    {a : A} (ha : a ∈ productsLe K x D) (hne : a ≠ 0)
    (P : Ideal A) (hP : P ∈ (Ideal.span {a}).minimalPrimes)
    (hq : IsHilbertPoly K (⇑(Ideal.Quotient.mkₐ K P) ∘ x) q)
    (hy : Algebra.adjoin K (Set.range (⇑(Ideal.Quotient.mkₐ K P) ∘ x)) = ⊤) :
    p.natDegree = q.natDegree + 1 ∧ projectiveDegree q ≤ projectiveDegree p * D := by
  have := ft hx
  have := Algebra.FiniteType.isNoetherianRing K A
  have : P.IsPrime := hP.1.1
  obtain ⟨lt, ineq⟩ := cut hp hq (cut_hilbert _ ha hne (Ideal.Quotient.eq_zero_iff_mem.mpr
    (hP.1.2 (Ideal.subset_span rfl))))
  suffices h : p.natDegree ≤ q.natDegree + 1 from ⟨le_antisymm h lt, ineq (le_antisymm h lt)⟩
  let z : PrimeSpectrum A := ⟨P, this⟩
  have e := Algebra.FiniteType.height_add_coheight_eq K z
  rw [WithBot.coe_add, coheight, ← z.height_eq_orderHeight, dim hx hp, dim hy hq] at e
  have h := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hP
  have := e.symm.trans_le (add_le_add (WithBot.coe_le_coe.mpr h) le_rfl)
  rw [add_comm]
  exact_mod_cast this

private lemma cascade [IsDomain A] [IsDomain B] {t : σ → B} (hq : IsHilbertPoly K t q)
    (ht : Generated (rel K t) D)
    (hx : Algebra.adjoin K (Set.range x) = ⊤) (hp : IsHilbertPoly K x p)
    (f : A →ₐ[K] B) (hf : ⇑f ∘ x = t) :
    projectiveDegree q * D^q.natDegree ≤ projectiveDegree p * D^p.natDegree := by
  induction hdeg : p.natDegree using Nat.strong_induction_on generalizing A p with
  | h n ih =>
    have ev (b : MvPolynomial σ K) : f (aeval x b) = aeval t b :=
      DFunLike.congr_fun ((comp_aeval x f).trans (congrArg aeval hf)) b
    by_cases e : rel K t ≤ rel K x
    · have r : rel K t = rel K x := le_antisymm e fun b hb =>
        (ev b).symm.trans (by rw [show aeval x b = 0 from hb, map_zero])
      obtain ⟨m, hm⟩ := exists_graded σ
      have : q = p := hq.unique K (by
        filter_upwards [hp] with n hn
        rw [hn, ← hm.cumulative_hist, ← hm.cumulative_hist, r])
      rw [this, hdeg]
    obtain ⟨s, hs, hd⟩ := ht
    rw [← hs, Ideal.span_le] at e
    obtain ⟨b, hb, (hne : aeval x b ≠ 0)⟩ := Set.not_subset.mp e
    have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
    obtain ⟨P, hP, hker⟩ := Ideal.exists_minimalPrimes_le (J := RingHom.ker f)
      ((Ideal.span_singleton_le_iff_mem _).mpr ((ev b).trans
        (show b ∈ rel K t from hs ▸ Ideal.subset_span hb)))

    have : P.IsPrime := hP.1.1
    let z := ⇑(Ideal.Quotient.mkₐ K P) ∘ x
    obtain ⟨r, hr⟩ := hilbert_exists K z
    have hz : Algebra.adjoin K (Set.range z) = ⊤ := by
      apply gen_iff.mpr
      rw [show z = fun i => Ideal.Quotient.mkₐ K P (x i) from rfl, ← comp_aeval]
      exact (Ideal.Quotient.mkₐ_surjective K P).comp (gen_iff.mp hx)
    obtain ⟨hdeg', hm⟩ := section_degree hx hp (aeval_productsLe (hd b hb) x) hne P hP hr hz
    refine (ih r.natDegree (by omega) hz hr (Ideal.Quotient.liftₐ P f fun _ ha => hker ha) hf rfl).trans ?_
    rw [← hdeg, hdeg', pow_succ', ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hm (by positivity)

/-- Bézout bound retaining the codimension exponent. -/
theorem bezout [IsDomain A] (hp : IsHilbertPoly K x p) (hx : Generated (rel K x) D) :
    (∀ n, hilbert K x n ≤ (n + Nat.card σ).choose (Nat.card σ)) ∧
    p.natDegree ≤ Nat.card σ ∧
    projectiveDegree p * D^p.natDegree ≤ (D : ℚ)^Nat.card σ := by
  let z := (X : σ → MvPolynomial σ K)
  have h := hilbert_ai K z (algebraicIndependent_X ..)
  have hq : IsHilbertPoly K z (Polynomial.preHilbertPoly ℚ (Nat.card σ) 0) :=
    Eventually.of_forall fun n => by
      rw [h, Polynomial.preHilbertPoly_eq_choose_add_sub _ _ (Nat.zero_le (n + Nat.card σ)), tsub_zero]
  have e : ⇑(aeval x) ∘ z = x := funext fun _ => aeval_X ..
  have f := hilbert_map_le (x := z) (aeval x)
  rw [e] at f
  refine ⟨fun n => (f n).trans_eq (h n), ?_, ?_⟩
  · simpa only [Polynomial.natDegree_preHilbertPoly] using (dom hp hq f).1
  refine (cascade hp hx (by simp [z]) hq (aeval x) e).trans_eq ?_
  rw [projectiveDegree, Polynomial.leadingCoeff, Polynomial.natDegree_preHilbertPoly,
    Polynomial.coeff_preHilbertPoly_self]
  simp [Nat.factorial_ne_zero]

private lemma map_invariant [IsDomain A] [Nontrivial B] (hx : Algebra.adjoin K (Set.range x) = ⊤)
    (f : A →ₐ[K] B) (hp : IsHilbertPoly K x p) (hq : IsHilbertPoly K (⇑f ∘ x) q)
    (hd : p.natDegree ≤ q.natDegree) : q = p := by
  apply hq.unique K
  suffices hf : Function.Injective f by simpa [IsHilbertPoly, hilbert_map_of_injective f hf] using hp
  rw [injective_iff_map_eq_zero]
  intro a h0
  by_contra hne
  obtain ⟨b, rfl⟩ := gen_iff.mp hx a
  exact (cut hp hq (cut_hilbert f (aeval_productsLe le_rfl x) hne h0)).1.not_ge hd

private def cons (x : σ → A) (a : A) (i : Option σ) : A :=
  i.elim a x

private lemma cons_aux [Nontrivial A] (a : A) (hp : IsHilbertPoly K x p)
    (hq : IsHilbertPoly K (cons x a) q) (hd : p.natDegree < q.natDegree)
    {S : Type} [CommRing S] [Algebra K S] [IsDomain S] (x' : σ → S)
    (gen : Algebra.adjoin K (Set.range x') = ⊤)
    (f : S →ₐ[K] A) (hf : Function.Injective f) (hfx : ⇑f ∘ x' = x) :
    projectiveDegree p ≤ projectiveDegree q := by
  subst x
  let z : Option σ → Polynomial S := cons (Polynomial.C ∘ x') Polynomial.X
  let T := Algebra.adjoin K (Set.range z)
  have hz : T = ⊤ := by
    have hx : Polynomial.X ∈ T := Algebra.subset_adjoin ⟨none, rfl⟩
    have hc (a : S) : Polynomial.C a ∈ T := by
      have : Algebra.adjoin K (Set.range x') ≤ T.comap Polynomial.CAlgHom :=
        Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact Algebra.subset_adjoin ⟨some i, rfl⟩)
      rw [gen] at this
      exact this (show a ∈ (⊤ : Subalgebra K S) from trivial)
    apply top_unique
    rintro w -
    induction w using Polynomial.induction_on' with
    | add _ _ h₁ h₂ => exact T.add_mem h₁ h₂
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      exact T.mul_mem (hc _) (T.pow_mem hx _)
  obtain ⟨r, hr⟩ := hilbert_exists K z

  have dr : r.natDegree = p.natDegree + 1 := by
    have := ft gen
    have := Algebra.FiniteType.isNoetherianRing K S
    have eq := (dim hz hr).symm
    have hp' : IsHilbertPoly K x' p := by
      simpa only [IsHilbertPoly, hilbert_map_of_injective f hf] using hp
    rw [Polynomial.ringKrullDim_of_isNoetherianRing, dim gen hp'] at eq
    exact_mod_cast eq
  let ev (a : A) := Polynomial.aevalTower f a
  have eval (a : A) : ⇑(ev a) ∘ z = cons (⇑f ∘ x') a := by
    funext i
    cases i with
    | none => exact Polynomial.aevalTower_X f a
    | some i => exact Polynomial.aevalTower_C f a (x' i)
  rw [← eval] at hq
  rw [map_invariant hz (ev a) hr hq (by omega)]
  have ch := cut_hilbert (x := z) (D := 1) (ev 0) (by
      rw [productsLe, pow_one]; exact Submodule.subset_span (Or.inr ⟨none, rfl⟩))
    (Polynomial.X_ne_zero (R := S)) (Polynomial.aevalTower_X f 0)
  rw [eval] at ch
  have i := hilbert_mono (K := K) (x := ⇑f ∘ x') (x' := cons (⇑f ∘ x') 0)
    (Set.range_subset_iff.mpr fun i => ⟨some i, rfl⟩)
  simpa using (cut hr hp (D := 1) fun n => le_trans (Nat.add_le_add_right (i n) _) (ch n)).2 dr

private lemma cons_mono [IsDomain A] (a : A) (hp : IsHilbertPoly K x p)
    (hq : IsHilbertPoly K (cons x a) q) : projectiveDegree p ≤ projectiveDegree q := by
  obtain ⟨hd, h⟩ := dom hp hq (hilbert_mono (Set.range_subset_iff.mpr fun i => ⟨some i, rfl⟩))
  rcases hd.eq_or_lt with hd|hd
  · exact h hd
  let S := Algebra.adjoin K (Set.range x)
  let x' : σ → S := fun i => ⟨x i, Algebra.subset_adjoin (Set.mem_range_self _)⟩
  refine cons_aux a hp hq hd x' ?_ S.val Subtype.val_injective rfl
  have h : S ≤ (Algebra.adjoin K (Set.range x')).map S.val :=
    Algebra.adjoin_le (by
      rintro _ ⟨i, rfl⟩
      exact ⟨x' i, Algebra.subset_adjoin (Set.mem_range_self _), rfl⟩)
  refine top_unique fun b _ => ?_
  obtain ⟨c, hc, e⟩ := h b.property
  exact (Subtype.ext e : c = b) ▸ hc

theorem monotone [IsDomain A] {z : τ → A}
    (hp : IsHilbertPoly K x p) (hq : IsHilbertPoly K z q)
    (hx : Set.range x ⊆ Set.range z) : projectiveDegree p ≤ projectiveDegree q := by
  induction h : (Set.range z \ Set.range x).ncard using Nat.strong_induction_on generalizing σ p with
  | h n ih =>
    by_cases hz : Set.range z ⊆ Set.range x
    · obtain ⟨d, f⟩ := dom hp hq (hilbert_mono hx)
      exact f (le_antisymm d (dom hq hp (hilbert_mono hz)).1)

    obtain ⟨a, ha, hn⟩ := Set.not_subset.mp hz
    obtain ⟨r, hr⟩ := hilbert_exists K (cons x a)
    have lt : (Set.range z \ Set.range (cons x a)).ncard < n := by
      rw [← h]
      apply Set.ncard_lt_ncard _ ((Set.finite_range _).sdiff)
      refine ⟨?_, fun h => (h ⟨ha, hn⟩).2 ⟨none, rfl⟩⟩
      rintro b ⟨hb, hb'⟩
      refine ⟨hb, ?_⟩
      rintro ⟨i, rfl⟩
      exact hb' ⟨some i, rfl⟩
    refine (cons_mono a hp hr).trans (ih _ lt hr ?_ rfl)
    rintro _ ⟨-|i, rfl⟩
    · exact ha
    exact hx (Set.mem_range_self i)

variable (K) (E : Type) [Field E] [Algebra K E] [Algebra E A] [IsScalarTower K E A]

private lemma tower_lo (x : σ → A) (n : ℕ) : hilbert E x n ≤ hilbert K x n := by
  obtain ⟨m, hm⟩ := exists_graded σ
  let s := stdThrough m (rel E x) n
  have h : IsBasisLe E x n s := hm.isBasisLe x n
  let f : s → productsLe K x n := fun i => ⟨mpow x i, by
    rw [productsLe_span]
    exact Submodule.subset_span ⟨i.val, h.1 _ i.property, rfl⟩⟩
  have li : LinearIndependent K f := by
    apply LinearIndependent.of_comp (productsLe K x n).subtype
    exact LinearIndependent.restrict_scalars (K := E)
      (by simpa [Algebra.smul_def] using (algebraMap K E).injective) h.2.1
  rw [← h.card]
  simpa [hilbert] using li.fintype_card_le_finrank

private lemma tower_hi [FiniteDimensional K E] (x : σ → A) (n : ℕ) :
    hilbert K x n ≤ Module.finrank K E * hilbert E x n := by
  rw [hilbert, hilbert, Module.finrank_mul_finrank]
  have : Module.Finite K ((productsLe E x n).restrictScalars K) :=
    (show Module.Finite K (productsLe E x n) from Module.Finite.trans E _)
  exact Submodule.finrank_mono (show productsLe K x n ≤ (productsLe E x n).restrictScalars K by
    rw [productsLe_span, productsLe_span]
    exact Submodule.span_le.mpr Submodule.subset_span)

variable {K E} {z : τ → A}

omit [Finite τ] in
private lemma cleared [IsDomain A] {a : A} (ha : a ≠ 0)
    (hz : ∀ v ∈ insert 1 (Set.range z), a * v ∈ productsLe E x D)
    (n : ℕ) : hilbert E z n ≤ hilbert E x (D*n) := by
  have h : (Submodule.span E {a})^n * productsLe E z n ≤ productsLe E x (D*n) := by
    unfold productsLe
    rw [pow_mul, ← mul_pow, Submodule.span_mul_span]
    refine pow_le_pow_left' (Submodule.span_le.mpr ?_) _
    rintro _ ⟨_, rfl, v, hv, rfl⟩
    exact hz v hv
  let f : productsLe E z n →ₗ[E] productsLe E x (D*n) :=
    (LinearMap.mulLeft E (a^n)).restrict fun _ hu =>
      h (Submodule.mul_mem_mul (Submodule.pow_mem_pow (Submodule.span E {a}) (Submodule.subset_span rfl) _) hu)
  exact f.finrank_le_finrank_of_injective fun _ _ e =>
    Subtype.ext (mul_left_cancel₀ (pow_ne_zero n ha) (congrArg Subtype.val e))

omit [Algebra K E] [IsScalarTower K E A] in
private lemma sandwich [IsDomain A] {w : ℕ} (hw : 0 < w) (hD : 0 < D)
    (hp : IsHilbertPoly E x p) (hq : IsHilbertPoly K z q)
    (lo : ∀ n, hilbert E x n ≤ hilbert K z n)
    (hi : ∀ n, hilbert K z n ≤ w * hilbert E x (D*n)) :
    q.natDegree = p.natDegree ∧
    projectiveDegree q ≤ w * (projectiveDegree p * D^p.natDegree) := by
  let t := Polynomial.C (D : ℚ) * Polynomial.X
  let r := Polynomial.C (w : ℚ) * p.comp t
  have td : t.natDegree = 1 := by
    rw [Polynomial.natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr (by positivity)),
      Polynomial.natDegree_X]
  have rd : r.natDegree = p.natDegree := by
    rw [Polynomial.natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr (by positivity)),
      Polynomial.natDegree_comp, td, mul_one]
  have lo' := Growth.compare_degree (q := q) le_rfl (coeff_pos hp) (by
    filter_upwards [hp, hq] with n h1 h2
    rw [h1, h2]; exact_mod_cast lo n)
  have hi' : ∀ᶠ n : ℕ in atTop, q.eval (n : ℚ) ≤ r.eval (n : ℚ) := by
    have ht : Tendsto (fun n => D*n) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hD) tendsto_id
    filter_upwards [ht.eventually hp, hq] with n h1 h2
    rw [h2, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [Nat.cast_mul] at h1
    rw [h1]
    exact_mod_cast hi n
  have e := le_antisymm ((Growth.compare_degree le_rfl (coeff_pos hq) hi').trans_eq rd) lo'
  have coeff := Growth.compare_coeff le_rfl (rd.trans e.symm).le hi'
  rw [e, ← rd, Polynomial.coeff_natDegree] at coeff
  refine ⟨e, ?_⟩
  unfold projectiveDegree
  rw [Polynomial.leadingCoeff, e, ← rd]
  apply (mul_le_mul_of_nonneg_left coeff (Nat.cast_nonneg _)).trans_eq
  rw [rd, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_comp (by rw [td]; decide),
    Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_C,
    Polynomial.leadingCoeff_X]
  ring

theorem bounds [IsDomain A] [FiniteDimensional K E] {a : A} {d : ℕ}
    (hD : d+1 ≤ D) (hne : a ≠ 0) (ha : a ∈ productsLe E x d)
    (hx : Generated (rel E x) D)
    (hz : ∀ i, a * z i ∈ productsLe E x D) (hq : IsHilbertPoly K z q) :
    (∀ n, hilbert K z n ≤ Module.finrank K E * (D*n + Nat.card σ).choose (Nat.card σ)) ∧
    q.natDegree ≤ Nat.card σ ∧
    projectiveDegree q ≤ ((Module.finrank K E * D^Nat.card σ : ℕ) : ℚ) := by
  let w := Sum.elim x z
  obtain ⟨p, hp⟩ := hilbert_exists E x
  obtain ⟨r, hr⟩ := hilbert_exists K w
  obtain ⟨hb, hpd, hpe⟩ := bezout hp hx
  have lo (n) : hilbert E x n ≤ hilbert K w n :=
    (tower_lo K E x n).trans (hilbert_mono (x := x) (x' := w) (K := K) (Set.range_subset_iff.mpr fun i => ⟨Sum.inl i, rfl⟩) _)
  have hi (n) : hilbert K w n ≤ Module.finrank K E * hilbert E x (D*n) := by
    refine (tower_hi K E w n).trans (Nat.mul_le_mul_left _ (cleared (z := w) (x := x) (D := D) (E := E) hne ?_ _))
    have h (b : A) (hb : b ∈ insert 1 (Set.range x)) : a * b ∈ productsLe E x D := by
      rw [show D = d+1 + (D-(d+1)) by omega, productsLe, pow_add, pow_succ]
      rw [← mul_one (a*b)]
      exact Submodule.mul_mem_mul (Submodule.mul_mem_mul ha
        (Submodule.subset_span hb)) (one_productsLe E x (D-(d+1)))

    rintro b (rfl|⟨i|i, rfl⟩)
    · exact h _ (.inl rfl)
    · exact h _ (.inr (Set.mem_range_self i))
    · exact hz i
  obtain ⟨rd, hre⟩ := sandwich (w := Module.finrank K E) (D := D) Module.finrank_pos (by omega) hp hr lo hi
  have sub : Set.range z ⊆ Set.range w := Set.range_subset_iff.mpr fun i => ⟨Sum.inr i, rfl⟩
  refine ⟨fun n => ((hilbert_mono sub n).trans (hi n)).trans (Nat.mul_le_mul_left _ (hb _)),
    (dom hq hr (hilbert_mono sub)).1.trans (rd.le.trans hpd),
    ((monotone hq hr sub).trans hre).trans ?_⟩
  rw [Nat.cast_mul, Nat.cast_pow]
  exact mul_le_mul_of_nonneg_left hpe (Nat.cast_nonneg _)

/-- Bounds on the Hilbert function, dimension and degree of a rational image.
The coordinates of `z` are values at `x` of the given fractions with nonzero
denominator. The bound `D` on generating degrees in the relation ideal of `x`
must exceed the sum of numerator and denominator degrees. -/
theorem sparse [IsDomain A] [FiniteDimensional K E] {ι : Type} [Fintype ι]
    (hx : Generated (rel E x) D)
    (f g : ι → MvPolynomial σ E)
    (hD : (∑ i, ((f i).totalDegree + (g i).totalDegree)) < D)
    (hz : ∀ j, ∃ i, aeval x (g i) ≠ 0 ∧ aeval x (g i) * z j = aeval x (f i))
    (hq : IsHilbertPoly K z q) :
    (∀ n, hilbert K z n ≤ Module.finrank K E * (D*n + Nat.card σ).choose (Nat.card σ)) ∧
    q.natDegree ≤ Nat.card σ ∧
    projectiveDegree q ≤ ((Module.finrank K E * D^Nat.card σ : ℕ) : ℚ) := by
  classical
  let s := Finset.univ.filter (fun i => aeval x (g i) ≠ 0)
  rw [Finset.sum_add_distrib] at hD

  have hg (t : Finset ι) : (∏ i ∈ t, g i).totalDegree ≤ ∑ i, (g i).totalDegree :=
    (totalDegree_finsetProd t g).trans (Finset.sum_le_univ_sum_of_nonneg (by intros; exact Nat.zero_le _))
  refine bounds ?_ ?_ (aeval_productsLe (hg s) x) hx ?_ hq
  · omega
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun _ hi => (Finset.mem_filter.mp hi).2
  · intro j
    obtain ⟨i, hne, e⟩ := hz j
    have hi : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    rw [← s.prod_erase_mul g hi, map_mul, mul_assoc, e, ← map_mul]
    apply aeval_productsLe _ x
    refine (totalDegree_mul ..).trans ?_
    rw [add_comm]
    exact (Nat.add_le_add (Finset.single_le_sum (f := fun i => (f i).totalDegree)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) (hg _)).trans hD.le

end ImageDegree
end OAI.NumberTheory.Transcendence.PeriodRelations.Groebner
