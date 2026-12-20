module

public import OAI.RingTheory.LogValuation.RationalRank
public import OAI.RingTheory.LogValuation.GradedIndependence
public import OAI.RingTheory.Dimension.TranscendenceDegree

/-!
# Abhyankar valuations

By `LogValuation.enatTrdeg_graded_le`, the associated graded ring has transcendence degree at
most that of the base algebra. `LogValuation.IsAbhyankar` means equality holds. These are
extended natural transcendence degrees (`enatTrdeg`); see `LogValuation.isAbhyankar_iff`
for the finite trdeg criterion. The proof uses lifting of algebraic independence
of symbols (`GradedIndependence`).

We obtain bounds on rational rank (and countability of the value group in the
finite trdeg case), monotonicity in coarsening, and existence of adapted
transcendence bases.
-/

@[expose] public section

open Function Set
open scoped nonZeroDivisors

open OAI.RingTheory.Dimension

namespace OAI.RingTheory.LogValuation

variable {A Γ Δ ι : Type*} [CommRing A]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [AddCommGroup Δ] [LinearOrder Δ] [IsOrderedAddMonoid Δ]

variable (v : LogValuation A Γ)

lemma countable_valueGroup (h : v.rationalRank < ⊤) : Countable v.valueGroup :=
  countable_of_enatRank_lt_top h

lemma countable_range_value (h : v.rationalRank < ⊤) : (range v.value).Countable :=
  Set.Countable.mono Submodule.subset_span (v.countable_valueGroup h)

lemma span_range_principalSymbol (R : Type*) [Semiring R] [Module R v.AssociatedGraded] :
    Submodule.span R (range v.principalSymbol) = ⊤ := by
  apply top_unique
  intro z h; clear h
  induction z using v.principalSymbol_induction with
  | principalSymbol => exact Submodule.subset_span (mem_range_self _)
  | add _ _ hz ht => exact add_mem hz ht

lemma adjoin_range_principalSymbol (R : Type*) [CommSemiring R] [Algebra R v.AssociatedGraded] :
    Algebra.adjoin R (range v.principalSymbol) = ⊤ := by
  apply top_unique
  intro z h; clear h
  induction z using v.principalSymbol_induction with
  | principalSymbol => exact Algebra.subset_adjoin (mem_range_self _)
  | add _ _ hz ht => exact add_mem hz ht

lemma exists_isTranscendenceBasis_principalSymbol (R : Type*) [CommRing R] [Algebra R v.AssociatedGraded]
    [FaithfulSMul R v.AssociatedGraded] :
    ∃ s : Set A, IsTranscendenceBasis R (v.principalSymbol ∘ ((↑) : s → A)) :=
  exists_isTranscendenceBasis_subfamily (v.adjoin_range_principalSymbol R)

variable {R : Type*} [CommRing R] [Nontrivial R] [Algebra R v.AssociatedGraded]
    [FaithfulSMul R v.AssociatedGraded]

lemma natCast_le_enatTrdeg_graded_iff {n : ℕ} :
    n ≤ enatTrdeg R v.AssociatedGraded ↔ ∃ x : Fin n → A, AlgebraicIndependent R (v.principalSymbol ∘ x) := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := v.exists_isTranscendenceBasis_principalSymbol R
    rw [enatTrdeg_eq_card hs, ENat.card, Cardinal.natCast_le_toENat] at h
    obtain ⟨e⟩ : Nonempty (Fin n ↪ s) := by simpa [← Cardinal.lift_mk_le'] using h
    exact ⟨Subtype.val ∘ e, hs.1.comp e e.injective⟩
  · rintro ⟨x, hx⟩
    simpa using card_le_enatTrdeg hx

lemma enatTrdeg_graded_eq_natCast_iff {n : ℕ} :
    enatTrdeg R v.AssociatedGraded = n ↔ ∃ x : Fin n → A, IsTranscendenceBasis R (v.principalSymbol ∘ x) := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := v.natCast_le_enatTrdeg_graded_iff.mp h.ge
    exact ⟨x, (isTranscendenceBasis_of_enatTrdeg_le hx) (by simp [h])⟩
  · rintro ⟨x, hx⟩
    simpa using enatTrdeg_eq_card hx

lemma rationalRank_le_enatTrdeg_graded_base (R : Type*) [CommRing R] [Nontrivial R]
    [Algebra R v.AssociatedGraded]
    [v.grading.DegreeZeroScalars R] [FaithfulSMul R v.AssociatedGraded] :
    v.rationalRank ≤ enatTrdeg R v.AssociatedGraded := by
  obtain ⟨s, hs, hc⟩ := v.exists_linearIndependent_rationalRank
  rw [← hc]
  have hai : AlgebraicIndependent R (v.principalSymbol ∘ ((↑) : s → A)) := by
    refine v.grading.algebraicIndependent R (fun i => v.hasDegree_principalSymbol _) ?_ hs
    intro i hi
    apply hs.ne_zero i
    simp [value, v.principalSymbol_eq_zero.mp hi]
  exact card_le_enatTrdeg hai

variable {k : Type*} [Field k] [Algebra k A] [v.Trivial k]

/-- Equality in the extended transcendence-degree inequality for the graded ring.
No finiteness assumption is included; robustness properties often require finite trdeg.
For fields, this is equivalent to transcendence degree equaling rational rank plus
residue transcendence degree; see `AbhyankarResidue`. -/
def IsAbhyankar (k : Type*) [Field k] [Algebra k A] [v.Trivial k] : Prop :=
  enatTrdeg k v.AssociatedGraded = enatTrdeg k A

section

variable (k)

lemma enatTrdeg_graded_le : enatTrdeg k v.AssociatedGraded ≤ enatTrdeg k A := by
  obtain ⟨s, hs⟩ := v.exists_isTranscendenceBasis_principalSymbol k
  rw [enatTrdeg_eq_card hs]
  exact card_le_enatTrdeg (v.algebraicIndependent_of_principalSymbol hs.1)

lemma rationalRank_le_enatTrdeg_graded : v.rationalRank ≤ enatTrdeg k v.AssociatedGraded :=
  v.rationalRank_le_enatTrdeg_graded_base k

lemma rationalRank_le_enatTrdeg : v.rationalRank ≤ enatTrdeg k A :=
  (v.rationalRank_le_enatTrdeg_graded k).trans (v.enatTrdeg_graded_le k)

lemma enatTrdeg_graded_coarser (w : LogValuation A Δ) [w.Trivial k]
    (h : ∀ a b, v a ≤ v b → w a ≤ w b)
    (hn : ∀ a, v a ≠ ⊥ → w a ≠ ⊥) :
    enatTrdeg k v.AssociatedGraded ≤ enatTrdeg k w.AssociatedGraded := by
  obtain ⟨s, hs⟩ := v.exists_isTranscendenceBasis_principalSymbol k
  rw [enatTrdeg_eq_card hs]
  exact card_le_enatTrdeg (v.algebraicIndependent_principalSymbol_coarser w h hn hs.1)

lemma enatTrdeg_graded_le_map (φ : Γ →+o Δ) :
    enatTrdeg k v.AssociatedGraded ≤ enatTrdeg k (v.map φ).AssociatedGraded :=
  v.enatTrdeg_graded_coarser k _
    (fun _ _ h => (OrderHomClass.monotone φ).withBot_map h)
    (fun _ => WithBot.map_eq_bot_iff.not.mpr)

lemma enatTrdeg_graded_eq_of_equiv (w : LogValuation A Δ) [w.Trivial k]
    (h : ∀ a b, v a ≤ v b ↔ w a ≤ w b) :
    enatTrdeg k v.AssociatedGraded = enatTrdeg k w.AssociatedGraded := by
  have hn (x : A) : v x ≠ ⊥ ↔ w x ≠ ⊥ := by simpa using (h x 0).not
  exact le_antisymm (v.enatTrdeg_graded_coarser k w (fun a b => (h a b).mp) (fun _ => (hn _).mp))
    (w.enatTrdeg_graded_coarser k v (fun a b => (h a b).mpr) (fun _ => (hn _).mpr))

lemma enatTrdeg_graded_map {φ : Γ →+o Δ} (hφ : Set.InjOn φ v.valueGroup) :
    enatTrdeg k (v.map φ).AssociatedGraded = enatTrdeg k v.AssociatedGraded := by
  symm
  apply v.enatTrdeg_graded_eq_of_equiv
  intro a b
  rw [map_apply, map_apply]
  by_cases ha : v a = ⊥
  · simp [ha]
  by_cases hb : v b = ⊥
  · simp [hb, ha]
  rw [v.eq_value_of_ne_bot ha, v.eq_value_of_ne_bot hb, WithBot.map_coe, WithBot.map_coe,
    WithBot.coe_le_coe, WithBot.coe_le_coe]
  refine ⟨fun h => (OrderHomClass.monotone φ) h, fun h => ?_⟩
  by_contra! h'
  exact h'.ne' (hφ (v.value_mem_valueGroup _) (v.value_mem_valueGroup _)
    (le_antisymm h ((OrderHomClass.monotone φ) h'.le)))

end

lemma rationalRank_lt_top (h : enatTrdeg k A < ⊤) : v.rationalRank < ⊤ :=
  lt_of_le_of_lt (v.rationalRank_le_enatTrdeg k) h

lemma isAbhyankar_of_le (h : enatTrdeg k A ≤ enatTrdeg k v.AssociatedGraded) : v.IsAbhyankar k :=
  le_antisymm (v.enatTrdeg_graded_le k) h

lemma isAbhyankar_of_algebraicIndependent {x : ι → A}
    (hx : AlgebraicIndependent k (v.principalSymbol ∘ x)) (h : enatTrdeg k A ≤ ENat.card ι) :
    v.IsAbhyankar k :=
  v.isAbhyankar_of_le (h.trans (card_le_enatTrdeg hx))

lemma isAbhyankar_of_isTranscendenceBasis [NoZeroDivisors A] {x : ι → A}
    (hx : IsTranscendenceBasis k x)
    (hx' : AlgebraicIndependent k (v.principalSymbol ∘ x)) :
    v.IsAbhyankar k :=
  v.isAbhyankar_of_algebraicIndependent hx' (enatTrdeg_eq_card hx).le

lemma isAbhyankar_iff {n : ℕ} (h : enatTrdeg k A = n) :
    v.IsAbhyankar k ↔ ∃ x : Fin n → A, AlgebraicIndependent k (v.principalSymbol ∘ x) := by
  rw [← v.natCast_le_enatTrdeg_graded_iff, ← h]
  exact ⟨fun hv => Eq.ge hv, v.isAbhyankar_of_le⟩

namespace IsAbhyankar

variable {v}

lemma enatTrdeg_graded (hv : v.IsAbhyankar k) : enatTrdeg k v.AssociatedGraded = enatTrdeg k A := hv

lemma coarser (hv : v.IsAbhyankar k) (w : LogValuation A Δ) [w.Trivial k]
    (h : ∀ a b, v a ≤ v b → w a ≤ w b)
    (hn : ∀ a, v a ≠ ⊥ → w a ≠ ⊥) :
    w.IsAbhyankar k :=
  w.isAbhyankar_of_le (hv.enatTrdeg_graded.ge.trans (v.enatTrdeg_graded_coarser k w h hn))

lemma map (hv : v.IsAbhyankar k) (φ : Γ →+o Δ) :
    (v.map φ).IsAbhyankar k :=
  (v.map φ).isAbhyankar_of_le (hv.enatTrdeg_graded.ge.trans (v.enatTrdeg_graded_le_map k φ))

lemma isTranscendenceBasis (hv : v.IsAbhyankar k) [Finite ι] {x : ι → A}
    (hx : IsTranscendenceBasis k (v.principalSymbol ∘ x)) :
    IsTranscendenceBasis k x :=
  isTranscendenceBasis_of_enatTrdeg_le (v.algebraicIndependent_of_principalSymbol hx.1)
    (hv.enatTrdeg_graded.ge.trans (enatTrdeg_eq_card hx).le)

lemma exists_basis_fin (hv : v.IsAbhyankar k) {n : ℕ} (h : enatTrdeg k A = n) :
    ∃ x : Fin n → A, IsTranscendenceBasis k x ∧ IsTranscendenceBasis k (v.principalSymbol ∘ x) := by
  obtain ⟨x, hx⟩ := v.enatTrdeg_graded_eq_natCast_iff.mp (hv.enatTrdeg_graded.trans h)
  exact ⟨x, hv.isTranscendenceBasis hx, hx⟩

lemma exists_basis (hv : v.IsAbhyankar k) (h : enatTrdeg k A < ⊤) :
    ∃ (n : ℕ) (x : Fin n → A),
      IsTranscendenceBasis k x ∧ IsTranscendenceBasis k (v.principalSymbol ∘ x) :=
  ⟨_, hv.exists_basis_fin (ENat.natCast_toNat h.ne).symm⟩

end IsAbhyankar

omit [Algebra k A] [v.Trivial k] in
lemma faithful_of_isAlgebraic (B : Type*) [CommRing B] [Algebra B A] [IsDomain A]
    [Algebra.IsAlgebraic B A]
    (h : ∀ b : B, b ≠ 0 → v (algebraMap B A b) ≠ ⊥) :
    v.Faithful where
  eq_bot_iff' {a} := by
    refine ⟨fun ha => ?_, fun e => e ▸ v.map_zero⟩
    by_contra hn
    obtain ⟨b, hb, y, hy⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := B) a).exists_nonzero_dvd
      (mem_nonZeroDivisors_of_ne_zero hn)
    exact h b hb (by rw [hy, v.map_mul, ha, WithBot.bot_add])

lemma faithful_of_isTranscendenceBasis [IsDomain A] {x : ι → A}
    (hx : IsTranscendenceBasis k x)
    (hx' : AlgebraicIndependent k (v.principalSymbol ∘ x)) :
    v.Faithful := by
  have := hx.isAlgebraic
  apply v.faithful_of_isAlgebraic (Algebra.adjoin k (range x))
  rintro ⟨b, hb⟩ hn
  change v b ≠ ⊥
  have hb0 : b ≠ 0 := fun e => hn (Subtype.ext e)
  clear hn
  rw [Algebra.adjoin_range_eq_range_aeval] at hb
  obtain ⟨p, rfl⟩ := hb
  obtain ⟨d, hd⟩ := MvPolynomial.support_nonempty.mpr (ne_zero_of_map hb0)
  change v (MvPolynomial.aeval x p) ≠ ⊥
  rw [v.mv_aeval_eq_sup hx', Ne, Finset.sup_eq_bot_iff]
  exact fun h => WithBot.coe_ne_bot (h d hd)

variable {v} in
lemma IsAbhyankar.faithful (hv : v.IsAbhyankar k) [IsDomain A] (h : enatTrdeg k A < ⊤) :
    v.Faithful := by
  obtain ⟨_n, _x, hx, hx'⟩ := hv.exists_basis h
  exact v.faithful_of_isTranscendenceBasis hx hx'.1

end OAI.RingTheory.LogValuation
