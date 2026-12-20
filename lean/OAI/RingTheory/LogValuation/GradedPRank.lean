module

public import OAI.RingTheory.LogValuation.OrthogonalPMonomials
public import OAI.RingTheory.LogValuation.AssociatedGraded
public import OAI.RingTheory.Frobenius.AlgebraicIndependence
public import OAI.RingTheory.Frobenius.ExtendBasis
public import OAI.RingTheory.Frobenius.Localization
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Graded p-rank and orthogonality

For a p-independent tuple, orthogonality of its p-monomials is equivalent
to p-independence of its principal symbols. The proof projects to each
homogeneous degree and compares initial forms of the terms in a p-expansion.

The p-rank of the fraction field of the associated graded ring is the
supremum of the sizes of such tuples, even if their entries must lie in a
prescribed subring with the given fraction field. It is at most the p-rank
of the original field.
-/

public section

open OAI.RingTheory.Frobenius

namespace OAI.RingTheory.LogValuation

/-! ## Independence of principal symbols -/

section

variable {A Γ : Type*} [CommRing A]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {ι : Type*} [Finite ι]
variable {p : ℕ} [NeZero p]
variable {v : LogValuation A Γ} {x : ι → A}

/-- Projecting a symbol amounts to taking an initial form. -/
private theorem proj_principalSymbol_aux (v : LogValuation A Γ) (d : Γ) (a : A) :
    v.grading.proj d (v.principalSymbol a) = v.initialForm d a := by
  rcases eq_or_ne (v.value a) d with rfl | h
  · rw [(v.hasDegree_principalSymbol a).proj_eq, v.initialForm_value]
  rw [(v.hasDegree_principalSymbol a).proj_eq_zero h]
  exact (v.initialForm_eq_zero.mpr (fun he => h (v.value_eq he))).symm

/-- Initial form of p-monomial term as a symbol p-monomial term. -/
private theorem initialForm_term (v : LogValuation A Γ) (d : Γ) (x : ι → A) (a : A) (e : ι → Fin p) :
    ∃ b : v.AssociatedGraded, b ^ p * pMonomial (fun i => v.principalSymbol (x i)) e =
      v.initialForm d (a ^ p * pMonomial x e) := by
  rcases eq_or_ne (v (a ^ p * pMonomial x e)) (d : WithBot Γ) with h | h
  · exact ⟨v.principalSymbol a, by rw [v.initialForm_eq_principalSymbol h, map_mul, map_pow, map_pMonomial]⟩
  · exact ⟨0, by rw [v.initialForm_eq_zero.mpr h, zero_pow (NeZero.ne p), zero_mul]⟩

/-- Initial form of a p-sum, given a bound on all terms. -/
private theorem initialForm_pSum {d : Γ} (c : (ι → Fin p) → A)
    (hc : ∀ e, v (c e ^ p * pMonomial x e) ≤ d) :
    ∃ b, pSum p (fun i => v.principalSymbol (x i)) b = v.initialForm d (pSum p x c) ∧
      ∀ e, b e ^ p * pMonomial (fun i => v.principalSymbol (x i)) e =
        v.initialForm d (c e ^ p * pMonomial x e) := by
  choose b hb using fun e => v.initialForm_term d x (c e) e
  let := Fintype.ofFinite (ι → Fin p)
  refine ⟨b, ?_, hb⟩
  rw [pSum_eq, pSum_eq, v.initialForm_sum (fun e _ => hc e)]
  exact Finset.sum_congr rfl (fun e _ => hb e)

/-- If the symbols are p-independent, there cannot be cancellation among the leading terms. -/
theorem orthogonalPMonomials_of_principalSymbol
    (h : IsPIndependent p (fun i => v.principalSymbol (x i))) :
    v.OrthogonalPMonomials p x := by
  intro c i
  by_contra! hi
  let := Fintype.ofFinite (ι → Fin p)
  obtain ⟨e, _, he⟩ := Finset.exists_max_image Finset.univ
    (fun e => v (c e ^ p * pMonomial x e)) ⟨i, Finset.mem_univ i⟩
  have hlt := hi.trans_le (he i (Finset.mem_univ _))
  have hd := v.eq_value_of_ne_bot (bot_lt_of_lt hlt).ne'
  obtain ⟨b, hb, hb'⟩ := initialForm_pSum c (fun j => (he j (Finset.mem_univ _)).trans_eq hd)
  have hb0 : b = 0 := h (by rw [hb, pSum_zero, v.initialForm_eq_zero_of_lt (hlt.trans_eq hd)])
  refine v.initialForm_ne_zero.mpr hd ?_
  rw [← hb', hb0, Pi.zero_apply, zero_pow (NeZero.ne p), zero_mul]

variable [IsFrobeniusExponent v.AssociatedGraded p]

theorem OrthogonalPMonomials.spanning_principalSymbol
    (h : v.OrthogonalPMonomials p x) (hx : IsPSpanning p x) :
    IsPSpanning p (fun i => v.principalSymbol (x i)) := by
  intro z
  induction z using v.graded_induction with
  | initialForm d a ha =>
    obtain ⟨c, rfl⟩ := hx a
    obtain ⟨b, hb, _⟩ := initialForm_pSum c (fun e => (h c e).trans ha)
    exact ⟨b, hb⟩
  | add _ _ hz ht =>
    obtain ⟨c, rfl⟩ := hz
    obtain ⟨b, rfl⟩ := ht
    exact ⟨c + b, pSum_add ..⟩

variable [IsFrobeniusExponent A p]

/-- A homogeneous projection of a symbol p-monomial term is the initial form of a
p-monomial term of at most that degree. -/
private theorem proj_term (d : Γ) (b : v.AssociatedGraded) (e : ι → Fin p) :
    ∃ a, v (a ^ p * pMonomial x e) ≤ d ∧
      v.grading.proj d (b ^ p * pMonomial (fun i => v.principalSymbol (x i)) e) =
        v.initialForm d (a ^ p * pMonomial x e) := by
  induction b using v.principalSymbol_induction with
  | principalSymbol a =>
    simp only [← map_pMonomial, ← map_pow, ← map_mul, proj_principalSymbol_aux]
    by_cases ha : v (a ^ p * pMonomial x e) = d
    · exact ⟨a, ha.le, rfl⟩
    · refine ⟨0, ?_⟩
      rw [v.initialForm_eq_zero.mpr ha, zero_pow (NeZero.ne p), zero_mul,
        v.initialForm_zero, v.map_zero]
      exact ⟨bot_le, rfl⟩
  | add _ _ hz ht =>
    obtain ⟨a, ha, ha'⟩ := hz
    obtain ⟨b, hb, hb'⟩ := ht
    refine ⟨a + b, ?_⟩
    simp only [IsFrobeniusExponent.add_pow, add_mul, map_add, ha', hb']
    exact ⟨v.map_add_le ha hb, (v.initialForm_add ha hb).symm⟩

private theorem term_eq_zero (h : v.OrthogonalPMonomials p x)
    (b : (ι → Fin p) → v.AssociatedGraded)
    (hb : pSum p (fun i => v.principalSymbol (x i)) b = 0) (e : ι → Fin p) :
    b e ^ p * pMonomial (fun i => v.principalSymbol (x i)) e = 0 := by
  let := Fintype.ofFinite (ι → Fin p)
  refine v.grading.proj_ext fun d => ?_
  choose c hc hc' using fun j => proj_term (x := x) d (b j) j
  have hle : v (pSum p x c) ≤ d := by
    rw [pSum_eq]
    exact v.map_sum_le (fun j _ => hc j)
  have h0 := congrArg (v.grading.proj d) hb
  rw [map_zero, pSum_eq, map_sum, Finset.sum_congr rfl (fun j _ => hc' j),
    ← v.initialForm_sum (fun j _ => hc j), ← pSum_eq, v.initialForm_eq_zero] at h0
  rw [hc', map_zero]
  exact v.initialForm_eq_zero_of_lt ((h c e).trans_lt (lt_of_le_of_ne hle h0))

theorem OrthogonalPMonomials.independent_principalSymbol_of_ne_bot (h : v.OrthogonalPMonomials p x)
    (hx : ∀ i, v (x i) ≠ ⊥) : IsPIndependent p (fun i => v.principalSymbol (x i)) := by
  rw [isPIndependent_iff]
  intro b hb
  ext e
  change b e = 0
  by_contra he
  have h0 := term_eq_zero h b hb e
  let := Fintype.ofFinite ι
  rw [pMonomial_eq] at h0
  exact mul_ne_zero (pow_ne_zero _ he) (Finset.prod_ne_zero_iff.mpr fun i _ =>
    pow_ne_zero _ (v.principalSymbol_eq_zero.not.mpr (hx i))) h0

theorem OrthogonalPMonomials.independent_principalSymbol [v.Faithful] (h : v.OrthogonalPMonomials p x)
    (hx : ∀ i, x i ≠ 0) : IsPIndependent p (fun i => v.principalSymbol (x i)) :=
  h.independent_principalSymbol_of_ne_bot (fun i => v.ne_bot (hx i))

end

/-! ## Comparing p-ranks -/

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {ι : Type*} [Finite ι] {p n : ℕ} [Fact p.Prime]

theorem OrthogonalPMonomials.algebraicIndependent
    {R : Type*} [CommRing R] [CharP R p] {v : LogValuation R Γ} [v.Faithful]
    {x : ι → R} (h : v.OrthogonalPMonomials p x)
    (k : Type*) [Field k] [Algebra k R] [v.Trivial k] [CharP k p] [PerfectRing k p]
    (hx : ∀ i, x i ≠ 0) :
    AlgebraicIndependent k (fun i => v.principalSymbol (x i)) :=
  (h.independent_principalSymbol hx).algebraicIndependent k

variable {K : Type*} [Field K] [CharP K p]
variable {v : LogValuation K Γ}

theorem OrthogonalPMonomials.card_le_pRank_graded
    {x : ι → K} (h : v.OrthogonalPMonomials p x) (hx : ∀ i, x i ≠ 0) :
    (Nat.card ι : ℕ∞) ≤ pRank p (FractionRing v.AssociatedGraded) :=
  ((h.independent_principalSymbol hx).localization (nonZeroDivisors v.AssociatedGraded)
    (FractionRing v.AssociatedGraded)).card_le_pRank

theorem exists_independent_orthogonalPMonomials_mem
    (R : Type*) [CommRing R] [Algebra R K] [IsFractionRing R K]
    (hle : (n : ℕ∞) ≤ pRank p (FractionRing v.AssociatedGraded)) :
    ∃ x : Fin n → K, IsPIndependent p x ∧ v.OrthogonalPMonomials p x ∧
      ∀ i, x i ∈ Set.range (algebraMap R K) := by
  let f := algebraMap v.AssociatedGraded (FractionRing v.AssociatedGraded)
  let g := f.toMonoidWithZeroHom.comp v.principalSymbol
  let s := Set.range (g ∘ algebraMap R K)
  have hs (z : v.AssociatedGraded) : f z ∈ pField p s := by
    induction z using v.principalSymbol_induction with
    | principalSymbol w =>
      obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective R w
      change g (_ / _) ∈ _
      rw [map_div₀]
      exact (pField p s).div_mem (subset_pField ⟨a, rfl⟩) (subset_pField ⟨b, rfl⟩)
    | add => rw [map_add]; exact (pField p s).add_mem ‹_› ‹_›
  have htop : pField p s = ⊤ := by
    refine top_unique fun w _ => ?_
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective v.AssociatedGraded w
    exact (pField p s).div_mem (hs a) (hs b)
  obtain ⟨y, hy, hm⟩ := exists_isPIndependent_mem hle htop
  choose z hz using hm
  let x := algebraMap R K ∘ z
  have he : y = fun i => f (v.principalSymbol (x i)) := funext fun i => (hz i).symm
  rw [he] at hy
  have ho := v.orthogonalPMonomials_of_principalSymbol (hy.of_map f (IsFractionRing.injective ..))
  refine ⟨x, ho.independent ?_, ho, fun i => ⟨z i, rfl⟩⟩
  intro i h0
  exact hy.ne_zero i (by simp [h0])

theorem exists_independent_orthogonalPMonomials
    (hle : (n : ℕ∞) ≤ pRank p (FractionRing v.AssociatedGraded)) :
    ∃ x : Fin n → K, IsPIndependent p x ∧ v.OrthogonalPMonomials p x :=
  let ⟨x, hx, ho, _⟩ := exists_independent_orthogonalPMonomials_mem K hle
  ⟨x, hx, ho⟩

variable (v p) in
theorem pRank_graded_le :
    pRank p (FractionRing v.AssociatedGraded) ≤ pRank p K := by
  refine pRank_le_iff.mpr fun n y hy => ?_
  have h := hy.card_le_pRank
  rw [Nat.card_fin] at h
  obtain ⟨x, hx, _⟩ := exists_independent_orthogonalPMonomials h
  simpa using hx.card_le_pRank

end OAI.RingTheory.LogValuation
