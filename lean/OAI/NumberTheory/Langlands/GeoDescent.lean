module

public import OAI.ArithmeticGeometry.Langlands.PEmbedding
public import OAI.NumberTheory.Langlands.LField.Basic
public import OAI.NumberTheory.Langlands.FRep.Defs
import OAI.NumberTheory.Langlands.Baire
import OAI.NumberTheory.Langlands.FRepMatrix
import OAI.NumberTheory.Langlands.SenDensity

/-!
# Models over completions of number fields

For a continuous representation on a finite-dimensional space over QpBar,
after enlarging a number field E inside Qbar, the representation descends to
the completion of E under a given p-adic embedding.
-/

public section

namespace OAI.NumberTheory.Langlands

open ArithmeticGeometry.Langlands

open IntermediateField Filter Topology

variable {p : ℕ} [Fact p.Prime]

namespace QpBar

/-- One element of a dense set suffices to generate a given finite extension. -/
theorem exists_adjoin_of_dense (L : IntermediateField ℚ_[p] (QpBar p))
    [FiniteDimensional ℚ_[p] L] {s : Set (QpBar p)} (hs : Dense s) :
    ∃ y ∈ s, L ≤ ℚ_[p]⟮y⟯ := by
  obtain ⟨x, hx⟩ := Field.exists_primitive_element ℚ_[p] L
  obtain ⟨y, hy, hxy⟩ :=
    ((mem_closure_iff_frequently.mp (hs x)).and_eventually
      (eventually_mem_adjoin_of_krasner ℚ_[p] x.val)).exists
  refine ⟨y, hy, fun z hz => ?_⟩
  have h : ℚ_[p]⟮x⟯ ≤ (ℚ_[p]⟮y⟯).comap L.val := adjoin_simple_le_iff.mpr hxy
  rw [hx] at h
  exact @h ⟨z, hz⟩ IntermediateField.mem_top

theorem adjoin_subset_range {k : Type} [NormedField k] [CompleteSpace k]
    {j : k →+* QpBar p} (hj : Isometry j)
    {x : QpBar p} (hx : x ∈ Set.range j) :
    ↑(ℚ_[p]⟮x⟯) ⊆ Set.range j := by
  have h (a : ℚ_[p]) : algebraMap _ _ a ∈ Set.range j := by
    induction a using (Padic.denseRange_ratCast p).induction_on with
    | hp => exact hj.isClosedEmbedding.isClosed_range.preimage (continuous_algebraMap _ _)
    | ih q =>
      rw [map_ratCast]
      exact SubfieldClass.ratCast_mem j.fieldRange q
  change ℚ_[p]⟮x⟯ ≤ j.fieldRange.toIntermediateField h
  exact adjoin_simple_le_iff.mpr hx

theorem denseRange_algClosure (σ : AlgClosure ℚ →+* QpBar p) : DenseRange σ := by
  let f := σ.toRatAlgHom
  have : IsAlgClosed f.fieldRange := IsAlgClosed.of_ringEquiv _ _ f.equivFieldRange.toRingEquiv
  refine (dense_algebraic p).mono fun x (hx : IsAlgebraic ℚ x) => ?_
  change x ∈ f.fieldRange
  exact hx.isIntegral.mem_intermediateField_of_minpoly_splits (IsAlgClosed.splits _)

end QpBar

/-- A fixed algebraic number belongs to all large located fields. -/
theorem LField.eventually_mem_subfield (x : AlgClosure ℚ) :
    ∀ᶠ E : LField in atTop, x ∈ E.subfield := by
  let F : LField :=
    ⟨ℚ⟮x⟯, adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)⟩
  filter_upwards [eventually_ge_atTop F] with E hE
  exact hE (mem_adjoin_simple_self ℚ x)

variable (σ : AlgClosure ℚ →+* QpBar p)

/-- A scalar is defined over the p-adic completions of all large located fields. -/
theorem QpBar.eventually_mem_range (x : QpBar p) :
    ∀ᶠ E : LField in atTop, ∀ (v : FinPlace E) (τ : PEmbedding p v.Comp),
      pEmbeddingRes ⟨v, τ⟩ = σ.comp E.emb → x ∈ Set.range τ.val := by
  have : FiniteDimensional ℚ_[p] (ℚ_[p]⟮x⟯) :=
    adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ :=
    QpBar.exists_adjoin_of_dense (ℚ_[p]⟮x⟯) (QpBar.denseRange_algClosure σ)
  filter_upwards [LField.eventually_mem_subfield y] with E hE v τ hτ
  obtain ⟨z, rfl⟩ := LField.mem_subfield.mp hE
  exact QpBar.adjoin_subset_range τ.property ⟨_, DFunLike.congr_fun hτ z⟩
    (hy (mem_adjoin_simple_self _ x))

namespace FRep

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {X : FRep (QpBar p) G}

theorem IsContinuous.exists_descent_of_dense (hx : X.IsContinuous)
    {s : Set (QpBar p)} (hs : Dense s) :
    ∃ y ∈ s, ∀ {k : Type} [NormedField k] [CompleteSpace k]
      (j : k →+* QpBar p), Isometry j → y ∈ Set.range j →
      ∃ Y : FRep k G, Y.IsContinuous ∧ (Y.map j).Iso X := by
  let b := Module.finBasis (QpBar p) X
  obtain ⟨L, _, hL⟩ := hx.exists_finite_matrix ℚ_[p] b
  obtain ⟨y, ys, hy⟩ := QpBar.exists_adjoin_of_dense L hs
  refine ⟨y, ys, ?_⟩
  intro k _ _ j hj hir
  obtain ⟨Y, hY⟩ := X.exists_map_iso_of_toMatrix b j
    (fun g i l => QpBar.adjoin_subset_range hj hir (hy (hL g i l)))
  exact ⟨Y, (isContinuous_map_iff hj.isEmbedding.isInducing).mp
    (hY.isContinuous_iff.mpr hx), hY⟩

/-- Descent to completions of all large located fields. -/
theorem IsContinuous.eventually_descent (hx : X.IsContinuous) :
    ∀ᶠ E : LField in atTop, ∀ (v : FinPlace E) (τ : PEmbedding p v.Comp),
      pEmbeddingRes ⟨v, τ⟩ = σ.comp E.emb →
      ∃ Y : FRep v.Comp G, Y.IsContinuous ∧ (Y.map τ.val).Iso X := by
  obtain ⟨y, _, hy⟩ := hx.exists_descent_of_dense dense_univ
  filter_upwards [QpBar.eventually_mem_range σ y] with E hE v τ hτ
  exact hy τ.val τ.property (hE v τ hτ)

end FRep
end OAI.NumberTheory.Langlands
