module

public import OAI.RingTheory.Frobenius.MonomialBound
public import OAI.RingTheory.Frobenius.ExtendBasis
import Mathlib.Data.Fintype.Order

/-!
# p-monomials in complete fields

The range of `pSum` in a complete normed field is closed. A p-independent
tuple in a complete normed field automatically satisfies `PMonomialBound` for some
finite constant. p-spanning extends under completion.

We prove these facts by the usual truncation and separation argument for
finite-dimensional subspaces, working directly with `pSum` instead of
introducing a base field of p-th powers. In particular there is no need to
assume a nontrivial norm.

The p-rank of the completion can drop. For a field of finite p-rank, it
is preserved precisely when the images of the monomials of a p-basis
satisfy a uniform bound. See `IsPBasis.pRank_eq_iff_exists_pMonomialBound`.
-/

namespace OAI.RingTheory.Frobenius

section

variable {ι : Type*} [Finite ι] {p : ℕ}
variable {E : Type*} [NormedField E]
variable [NeZero p] [IsFrobeniusExponent E p]
variable {x : ι → E} {s : Finset (ι → Fin p)} {e : ι → Fin p}

/-- p-sums supported on a finite set. -/
private def span (x : ι → E) (s : Finset (ι → Fin p)) : Set E :=
  {z | ∃ c, (∀ i, i ∉ s → c i = 0) ∧ pSum p x c = z}

section Span

variable [DecidableEq (ι → Fin p)]

/-- Removing the coefficient at `e`. -/
private theorem into_span (c : (ι → Fin p) → E)
    (hc : ∀ i, i ∉ insert e s → c i = 0) :
    c e ^ p * pMonomial x e - pSum p x c ∈ span x s := by
  refine ⟨Pi.single e (c e) - c, ?_, by rw [pSum_sub, pSum_single]⟩
  intro i hi
  rw [Pi.sub_apply]
  rcases eq_or_ne i e with rfl | h
  · rw [Pi.single_eq_same, sub_self]
  · rw [Pi.single_eq_of_ne h, hc i (by simpa [h] using hi), sub_self]

private theorem into_span_insert {a z : E}
    (h : a ^ p * pMonomial x e - z ∈ span x s) :
    z ∈ span x (insert e s) := by
  obtain ⟨c, hc, hc'⟩ := h
  refine ⟨Pi.single e a - c, ?_, by rw [pSum_sub, pSum_single, hc', sub_sub_cancel]⟩
  intro i hi
  obtain ⟨h, hi⟩ := not_or.mp (mt Finset.mem_insert.mpr hi)
  rw [Pi.sub_apply, Pi.single_eq_of_ne h, hc i hi, sub_self]

private theorem span_insert_eq (he : pMonomial x e ∈ span x s) :
    span x (insert e s) = span x s := by
  ext z
  constructor
  · obtain ⟨d, hd, hd'⟩ := he
    rintro ⟨c, hc, rfl⟩
    obtain ⟨b, hb, hb'⟩ := into_span (x := x) c hc
    refine ⟨c e • d - b, ?_, by rw [pSum_sub, pSum_smul, hd', hb', sub_sub_cancel]⟩
    intro i hi
    rw [Pi.sub_apply, Pi.smul_apply, hd i hi, hb i hi, smul_zero, sub_self]
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c, fun i hi => hc i (mt Finset.mem_insert_of_mem hi), rfl⟩

/-- Uniform separation for a new monomial controls its coefficient. -/
private theorem bound_of_notMem (hs : IsClosed (span x s)) (he : pMonomial x e ∉ span x s) :
    ∃ δ > (0 : ℝ), ∀ c : (ι → Fin p) → E, (∀ i, i ∉ insert e s → c i = 0) →
      ‖c e‖ ^ p * δ ≤ ‖pSum p x c‖ := by
  obtain ⟨δ, hδ, hsep⟩ := Metric.isOpen_iff.mp hs.isOpen_compl _ he
  refine ⟨δ, hδ, ?_⟩
  intro c hc
  by_cases hz : c e = 0
  · rw [hz, norm_zero, zero_pow (NeZero.ne p), zero_mul]
    exact norm_nonneg _
  have hc' : ∀ i, i ∉ insert e s → ((c e)⁻¹ • c) i = 0 := by
    intro i hi
    rw [Pi.smul_apply, hc i hi, smul_zero]
  have hm := into_span (x := x) _ hc'
  rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hz, one_pow, one_mul, pSum_smul] at hm
  by_contra! h
  refine hsep ?_ hm
  rw [Metric.mem_ball, dist_comm, dist_eq_norm_sub, sub_sub_cancel, norm_mul,
    norm_pow, norm_inv, inv_pow, inv_mul_lt_iff₀]
  · exact h
  exact pow_pos (norm_pos_iff.mpr hz) _

end Span

variable [CompleteSpace E]

private theorem isClosed_span (x : ι → E) (s : Finset (ι → Fin p)) :
    IsClosed (span x s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hempty : span x (∅ : Finset (ι → Fin p)) = {0} := by
      ext z
      constructor
      · rintro ⟨c, hc, rfl⟩
        have : c = 0 := funext fun i => hc i (Finset.notMem_empty _)
        rw [this, pSum_zero]
        exact Set.mem_singleton _
      · rw [Set.mem_singleton_iff]
        rintro rfl
        exact ⟨0, fun _ _ => rfl, pSum_zero _ _⟩
    rw [hempty]
    exact isClosed_singleton
  | @insert e s _ ih =>
    by_cases he : pMonomial x e ∈ span x s
    · rwa [span_insert_eq he]
    obtain ⟨δ, hδ, hsep⟩ := bound_of_notMem ih he
    refine IsSeqClosed.isClosed fun u z hu hz => ?_
    change ∀ n, ∃ c, (∀ i, i ∉ insert e s → c i = 0) ∧ pSum p x c = u n at hu
    choose c hc hc' using hu
    have hcau : CauchySeq (fun n => c n e) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hz.cauchySeq _ (mul_pos (pow_pos hε p) hδ)
      refine ⟨N, ?_⟩
      intro m hm n hn
      have h := hN m hm n hn
      rw [← hc', ← hc', dist_eq_norm_sub, ← pSum_sub] at h
      rw [dist_eq_norm_sub, ← Pi.sub_apply]
      apply lt_of_pow_lt_pow_left₀ p hε.le
      apply lt_of_mul_lt_mul_right _ hδ.le
      refine (hsep _ ?_).trans_lt h
      intro i hi
      rw [Pi.sub_apply, hc m i hi, hc n i hi, sub_self]
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hcau
    refine into_span_insert (a := a) (ih.mem_of_tendsto
      (((ha.pow p).mul_const _).sub hz) (.of_forall fun n => ?_))
    rw [← hc']
    exact into_span _ (hc n)

public section

theorem isClosed_range_pSum (p : ℕ) [NeZero p] [IsFrobeniusExponent E p] (x : ι → E) :
    IsClosed (Set.range (pSum p x)) := by
  classical
  let := Fintype.ofFinite (ι → Fin p)
  have : Set.range (pSum p x) = span x (Finset.univ : Finset (ι → Fin p)) := by
    ext z
    simp [Set.mem_range, span]
  rw [this]
  exact isClosed_span x _

theorem IsPIndependent.coeff_bound (hx : IsPIndependent p x) (e : ι → Fin p) :
    ∃ δ > (0 : ℝ), ∀ c : (ι → Fin p) → E,
      ‖c e‖ ^ p * δ ≤ ‖pSum p x c‖ := by
  classical
  let := Fintype.ofFinite (ι → Fin p)
  have he : pMonomial x e ∉ span x (Finset.univ.erase e) := by
    rintro ⟨c, hc, hc'⟩
    have h : c = Pi.single e 1 := by
      apply hx
      rw [hc', pSum_single, one_pow, one_mul]
    have := hc e (Finset.notMem_erase _ _)
    rw [h, Pi.single_eq_same] at this
    exact one_ne_zero this
  simpa [Finset.insert_erase (Finset.mem_univ _)] using
    bound_of_notMem (isClosed_span _ _) he

/-- The weighted monomial coefficients are bounded. -/
theorem IsPIndependent.exists_pMonomialBound (hx : IsPIndependent p x) :
    ∃ b : ℝ, PMonomialBound p x b := by
  choose δ hδ hbd using hx.coeff_bound
  obtain ⟨b, hb⟩ := Finite.exists_le fun e => ‖pMonomial x e‖ / δ e
  refine ⟨b, fun c e => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hb e) (norm_nonneg _))
  rw [norm_mul, norm_pow, div_mul_eq_mul_div, le_div_iff₀ (hδ e),
    mul_comm _ ‖pMonomial x e‖, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hbd e c) (norm_nonneg _)

/-- Spanning extends along a dense inclusion. -/
theorem IsPSpanning.map_of_denseRange {R : Type*} [CommRing R] {y : ι → R}
    (hy : IsPSpanning p y) (f : R →+* E) (hd : DenseRange f) :
    IsPSpanning p (fun i => f (y i)) := by
  intro z
  change z ∈ Set.range _
  refine hd.induction_on z (isClosed_range_pSum _ _) ?_
  intro r
  obtain ⟨c, rfl⟩ := hy r
  exact ⟨_, (map_pSum _ _ _ _).symm⟩

end

end

/-! ## Preservation of p-rank under dense field homomorphisms -/

public section

variable {K E : Type*} [Field K] [NormedField E] [CompleteSpace E]
    {ι : Type*} [Finite ι] {x : ι → K} {a : ℝ}

theorem pRank_le_of_denseRange (p : ℕ) [Fact p.Prime] [CharP K p] [CharP E p]
    (f : K →+* E) (hd : DenseRange f) :
    pRank p E ≤ pRank p K := by
  by_cases hf : pRank p K = ⊤
  · exact hf ▸ le_top
  obtain ⟨n, y, hy⟩ := exists_isPBasis_of_finite_pRank hf
  rw [hy.pRank_eq]
  exact (hy.spanning.map_of_denseRange f hd).pRank_le_card

namespace IsPBasis

variable {p : ℕ} [Fact p.Prime] [CharP K p] [CharP E p]

theorem map_of_pRank (hx : IsPBasis p x) (f : K →+* E) (hd : DenseRange f)
    (hp : pRank p E = pRank p K) : IsPBasis p (fun i => f (x i)) :=
  (hx.spanning.map_of_denseRange f hd).isPBasis (hp.trans hx.pRank_eq).ge

omit [CharP K p] in
theorem map_of_pMonomialBound (hx : IsPBasis p x) (f : K →+* E) (hd : DenseRange f)
    (hb : PMonomialBound p (fun i => f (x i)) a) : IsPBasis p (fun i => f (x i)) :=
  ⟨hb.independent (fun i => (map_ne_zero f).mpr (hx.ne_zero i)), hx.spanning.map_of_denseRange f hd⟩

theorem pRank_eq_iff_exists_pMonomialBound
    (hx : IsPBasis p x) (f : K →+* E) (hd : DenseRange f) :
    pRank p E = pRank p K ↔ ∃ b, PMonomialBound p (fun i => f (x i)) b :=
  ⟨fun hp => (hx.map_of_pRank f hd hp).independent.exists_pMonomialBound,
    fun ⟨_, hb⟩ => (hx.map_of_pMonomialBound f hd hb).pRank_eq.trans hx.pRank_eq.symm⟩

end IsPBasis

end

end OAI.RingTheory.Frobenius
