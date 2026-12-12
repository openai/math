module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Groebner.LowerSets
import OAI.NumberTheory.Transcendence.Groups.Affine.Locus

/-!
# General Hilbert theorem
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Groebner

open scoped MonomialOrder

open Cones Filter

namespace Growth

open Polynomial

-- From OAI.NumberTheory.Transcendence.PeriodRelations.PeriodRank.Degree (to limit imports)

variable {p q : ℚ[X]} {d : ℕ}

private lemma eventually_large (hp : p.natDegree ≤ d) (h : 0 < p.coeff d) :
    ∀ᶠ n : ℕ in atTop, p.coeff d ≤ p.eval (n : ℚ) := by
  induction d generalizing p with
  | zero =>
    exact Eventually.of_forall fun n => le_of_eq <| by
      conv => rhs; rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp), eval_C]
  | succ d ih =>
    have hd : p.divX.natDegree ≤ d := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro i hi
      rw [coeff_divX]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
    have hm := ih hd (by rwa [coeff_divX])
    rw [coeff_divX] at hm
    obtain ⟨m, hm'⟩ := exists_nat_gt ((p.coeff (d+1) - p.coeff 0) / p.coeff (d+1))
    filter_upwards [hm, eventually_ge_atTop m] with n hn hn'
    conv => rhs; rw [← p.divX_mul_X_add, eval_add, eval_mul, eval_X, eval_C]
    apply sub_le_iff_le_add.mp
    exact ((div_le_iff₀' h).mp (hm'.le.trans (Nat.cast_le.mpr hn'))).trans
      (mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg _))

lemma compare_coeff (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d)
    (h : ∀ᶠ n : ℕ in atTop, p.eval (n : ℚ) ≤ q.eval (n : ℚ)) :
    p.coeff d ≤ q.coeff d := by
  by_contra! hlt
  have hpos : 0 < (p - q).coeff d := by rwa [coeff_sub, sub_pos]
  obtain ⟨n, hn, h'⟩ := (h.and (eventually_large
    ((natDegree_sub_le _ _).trans (max_le hp hq)) hpos)).exists
  rw [eval_sub] at h'
  exact (hpos.trans_le h').not_ge (sub_nonpos.mpr hn)

lemma compare_degree (hp : p.natDegree ≤ d) (hc : 0 < p.coeff d)
    (h : ∀ᶠ n : ℕ in atTop, p.eval (n : ℚ) ≤ q.eval (n : ℚ)) : d ≤ q.natDegree := by
  by_contra! hlt
  have := hc.trans_le (compare_coeff hp hlt.le h)
  exact this.ne' (coeff_eq_zero_of_natDegree_lt hlt)

theorem choose_le_degree {s m : ℕ} (hs : s ≠ 0)
    (h : ∀ᶠ i : ℕ in atTop, (Nat.choose (i+m) m : ℚ) ≤ p.eval (↑(s*i))) :
    m ≤ p.natDegree := by
  refine (compare_degree (p := preHilbertPoly ℚ m 0)
    (q := p.comp (C (s : ℚ) * X)) (by rw [natDegree_preHilbertPoly])
    (by rw [coeff_preHilbertPoly_self]; positivity) ?_).trans ?_
  · filter_upwards [h] with i hi
    rw [preHilbertPoly_eq_choose_add_sub _ _ (Nat.zero_le _), eval_comp, eval_mul, eval_C, eval_X]
    simpa using hi
  · apply natDegree_comp_le.trans
    rw [natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr (by exact_mod_cast hs)), natDegree_X, mul_one]

end Growth

open MvPolynomial

variable {σ τ K A : Type*} [Field K] [CommRing A] [Algebra K A]

variable (K) in
theorem hilbert_ai [Finite τ] (z : τ → A) (hz : AlgebraicIndependent K z) (d : ℕ) :
    hilbert K z d = (d + Nat.card τ).choose (Nat.card τ) := by
  obtain ⟨m, hm⟩ := exists_graded τ
  have : standard m (rel K z) = Set.univ := by
    refine Set.eq_univ_of_forall fun e => ?_
    rintro ⟨p, hp, hn, _⟩
    exact hn (algebraicIndependent_iff.mp hz p hp)
  rw [← hm.cumulative_hist, this, cumulative_hist, Set.univ_inter, card_degree_le]

theorem aeval_productsLe {p : MvPolynomial σ K} {d} (hp : p.totalDegree ≤ d) (y : σ → A) :
    aeval y p ∈ productsLe K y d := by
  rw [← map_restrict]
  exact ⟨p, (mem_restrictTotalDegree ..).mpr hp, rfl⟩

variable (K) in
theorem one_productsLe (y : σ → A) (d : ℕ) : 1 ∈ productsLe K y d := by
  simpa using aeval_productsLe (K := K) (p := 1) (d := d) (by simp) y

variable (K) in
theorem compare_products [Finite τ] (y : σ → A) (z : τ → A)
    (hz : ∀ i, z i ∈ Algebra.adjoin K (Set.range y)) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ i, productsLe K z i ≤ productsLe K y (n*i) := by
  rw [Algebra.adjoin_range_eq_range_aeval] at hz
  let := Fintype.ofFinite τ
  choose p hp using hz
  let n := (Finset.univ.sup fun i => (p i).totalDegree) + 1
  refine ⟨n, Nat.succ_ne_zero _, fun i => ?_⟩
  rw [productsLe, productsLe, pow_mul]
  refine pow_le_pow_left' (Submodule.span_le.mpr ?_) _
  rintro _ (rfl | ⟨j, rfl⟩)
  · exact one_productsLe K y n
  rw [← hp j]
  exact aeval_productsLe (Nat.le_succ_of_le (Finset.le_sup (f := fun i => (p i).totalDegree)
    (Finset.mem_univ j))) y

variable [Finite σ] {y : σ → A}

theorem IsHilbertPoly.degree_ai {p : Polynomial ℚ} (hp : IsHilbertPoly K y p) [Finite τ]
    (z : τ → Algebra.adjoin K (Set.range y)) (hz : AlgebraicIndependent K z) :
    Nat.card τ ≤ p.natDegree := by
  let z' := (Algebra.adjoin K (Set.range y)).val ∘ z
  have hz' : AlgebraicIndependent K z' := hz.map' Subtype.val_injective
  obtain ⟨s, hs, h⟩ := compare_products K y z' fun i => (z i).property
  refine Growth.choose_le_degree hs ?_
  have ht : Tendsto (fun i => s * i) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left i (Nat.pos_of_ne_zero hs)) tendsto_id
  filter_upwards [ht.eventually hp] with i hi
  rw [hi, ← hilbert_ai K z' hz' i]
  exact Nat.cast_le.mpr (Submodule.finrank_mono (h i))

open Cardinal

theorem IsHilbertPoly.cardinal_ai {p : Polynomial ℚ} (hp : IsHilbertPoly K y p)
    (z : τ → Algebra.adjoin K (Set.range y)) (hz : AlgebraicIndependent K z) :
    #τ ≤ p.natDegree := by
  cases finite_or_infinite τ with
  | inl h =>
    let := Fintype.ofFinite τ
    simpa [mk_fintype, Nat.card_eq_fintype_card] using hp.degree_ai z hz
  | inr h =>
    let f := Infinite.natEmbedding τ
    have := hp.degree_ai _ (hz.comp (fun i : Fin (p.natDegree+1) => f i)
      (f.injective.comp Fin.val_injective))
    simp at this

theorem IsHilbertPoly.trdeg_le {p : Polynomial ℚ} (hp : IsHilbertPoly K y p) :
    Algebra.trdeg K (Algebra.adjoin K (Set.range y)) ≤ p.natDegree := by
  refine ciSup_le' fun i => hp.cardinal_ai _ i.2

omit [Finite σ] in
theorem ai_face {m : MonOrd σ} {s : Finset σ}
    (hs : orthant s ⊆ standard m (rel K y)) :
    AlgebraicIndependent K (fun i : s =>
      (⟨y i, Algebra.subset_adjoin (Set.mem_range_self _)⟩ :
        Algebra.adjoin K (Set.range y))) := by
  classical
  apply AlgebraicIndependent.of_comp (Algebra.adjoin K (Set.range y)).val
  rw [algebraicIndependent_iff]
  intro p hp
  apply rename_injective (fun i : s => i.val) Subtype.val_injective
  rw [map_zero]
  exact (li_mpow_iff ..).mp (li_mpow_standard y m) _
    (by rw [mem_rel, aeval_rename]; exact hp) (by
      rw [support_rename_of_injective Subtype.val_injective]
      intro e he
      obtain ⟨d, -, rfl⟩ := Finset.mem_image.mp he
      apply hs
      intro i hi
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hi)
      exact j.property)

theorem hilbert_pos [Nontrivial A] (K : Type*) [Field K] [Algebra K A]
    (y : σ → A) (d) : 0 < hilbert K y d := by
  let : Nontrivial (productsLe K y d) :=
    ⟨⟨⟨_, one_productsLe K y d⟩, 0, fun h => one_ne_zero (congrArg Subtype.val h)⟩⟩
  exact Module.finrank_pos

theorem IsHilbertPoly.ne_zero [Nontrivial A] {p : Polynomial ℚ} (hp : IsHilbertPoly K y p) :
    p ≠ 0 := by
  obtain ⟨d, h⟩ := hp.exists
  rintro rfl
  exact (hilbert_pos K y d).ne' (by simpa using h.symm)

theorem decomp_poly {m : MonOrd σ} (hm : graded m) {t}
    (ht : Decomp (standard m (rel K y)) t) :
    IsHilbertPoly K y (cumulativePoly t) := by
  obtain ⟨r, hr⟩ := exists_roots t
  filter_upwards [eventually_ge_atTop r] with d hd
  rw [cumulativePoly_eval (hr.mono hd), ← ht.eq, hm.cumulative_hist]

variable (K) in
theorem hilbert_exists (y : σ → A) :
    ∃ p, IsHilbertPoly K y p := by
  obtain ⟨m, hm⟩ := exists_graded σ
  obtain ⟨t, ht⟩ := Decomp.exists_decomp (standard_lower m (rel K y))
  exact ⟨_, decomp_poly hm ht⟩

theorem IsHilbertPoly.decomp {p : Polynomial ℚ} (hp : IsHilbertPoly K y p)
    {m : MonOrd σ} (hm : graded m) :
    ∃ t, Decomp (standard m (rel K y)) t ∧ p = cumulativePoly t ∧
      projectiveDegree p = (count p.natDegree t : ℚ) := by
  obtain ⟨t, ht⟩ := Decomp.exists_decomp (standard_lower m (rel K y))
  obtain rfl := hp.unique K (decomp_poly hm ht)
  exact ⟨_, ht, rfl, cumulativePoly_coeff dim_cumulativePoly⟩

theorem IsHilbertPoly.trdeg_eq {p : Polynomial ℚ} (hp : IsHilbertPoly K y p) :
    Algebra.trdeg K (Algebra.adjoin K (Set.range y)) = p.natDegree := by
  apply le_antisymm hp.trdeg_le
  obtain ⟨m, hm⟩ := exists_graded σ
  obtain ⟨t, ht, rfl, -⟩ := hp.decomp hm
  by_cases ht0 : t = 0
  · simp [ht0, cumulativePoly]

  obtain ⟨c, hc, hd⟩ := Cones.exists_max ht0
  obtain ⟨a, ha, hca⟩ := ht.face c hc
  refine le_trans (Nat.cast_le.mpr ((cumulativePoly_degree hd).trans hca)) ?_
  simpa [mk_fintype] using (ai_face ha).lift_cardinalMk_le_trdeg

theorem IsHilbertPoly.degree_pos [Nontrivial A] {p : Polynomial ℚ} (hp : IsHilbertPoly K y p) :
    ∃ e : ℕ, 0 < e ∧ projectiveDegree p = e := by
  obtain ⟨m, hm⟩ := exists_graded σ
  obtain ⟨t, -, -, he⟩ := hp.decomp hm
  refine ⟨_, Nat.pos_of_ne_zero (fun h => ?_), he⟩
  simp [projectiveDegree, hp.ne_zero, Nat.factorial_ne_zero, h] at he

theorem HilbertExists.of_hypotheses : HilbertExists where
  algebra {K _ _} _ _ _ _ _ y := by
    obtain ⟨p, hp⟩ := hilbert_exists K y
    exact ⟨_, hp, hp.ne_zero, hp.trdeg_eq, hp.degree_pos⟩
  field {K _ _} _ _ _ _ y := by
    obtain ⟨p, hp⟩ := hilbert_exists K y
    exact ⟨_, hp, hp.ne_zero, (Groups.trdeg_adjoin_field _).trans hp.trdeg_eq, hp.degree_pos⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.Groebner
