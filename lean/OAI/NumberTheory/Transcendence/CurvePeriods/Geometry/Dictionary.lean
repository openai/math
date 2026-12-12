module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Slopes
public import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Mag
public import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.RankBasics
public import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Global
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.BaseChange

/-! # Some dictionary lemmas

Auxiliary lemmas documenting equivalences in our formulations.
In particular:
* local rows vs. forms on the scalar extension;
* rank as availability of an independent list; compatibility of
  spanning systems with extension field coefficients;
* vacuity and tail issues in the generic lower bound;
* reading successive minima of boxes as actual infima of dilation
  factors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Filter Module

section LinearAlgebra

variable {K L V : Type} [Field K] [Field L] [Algebra K L]
  [AddCommGroup V] [Module K V]

open TensorProduct

namespace Tests

variable {J d : Type}


/-- Basis condition on the scalar extension. The underlying equivalence
of rows and forms is Mathlib's `LinearMap.liftBaseChangeEquiv`, with
`LinearMap.liftBaseChange_one_tmul` for evaluation. -/
lemma isBasis_tensor (A : Tests K L V) [Finite J] (r : J → A.ι) :
    A.IsBasis r ↔
      Submodule.span L (Set.range fun j => (A.row (r j)).liftBaseChange L) = ⊤ ∧
      LinearIndependent L (fun j => (A.row (r j)).liftBaseChange L) := by
  let e := LinearMap.liftBaseChangeEquiv (R := K) (M := V) (N := L) L
  apply and_congr
  · change _ ↔ Submodule.span L (Set.range (e.toLinearMap ∘ A.row ∘ r)) = ⊤
    rw [Set.range_comp, ← Submodule.map_span, Submodule.map_eq_top_iff]
    rfl
  · exact ⟨fun h => h.map' e.toLinearMap e.ker, LinearIndependent.of_comp e.toLinearMap⟩

/-- The rank in the common-rate box theorem is the usual local-field rank. -/
lemma rank_tensor [FiniteDimensional K V] (A : Tests K L V) :
    A.rank = finrank L (LinearMap.range ((LinearMap.pi A.row).liftBaseChange L)) := by
  rw [LinearMap.range_liftBaseChange, A.rank_eq_span_range]
  rfl

lemma spans_ofMatrix_iff (K : Type) [Field K] [Algebra K L]
    [Finite J] [Finite d] (M : Matrix J d L) (w : J → ℝ) :
    (ofMatrix K M w).Spans ↔ Submodule.span L (Set.range M.row) = ⊤ := by
  let e := (Pi.basisFun K d).constr (M' := L) L
  change Submodule.span L (Set.range (e.toLinearMap ∘ M.row)) = ⊤ ↔ _
  rw [Set.range_comp, ← Submodule.map_span, Submodule.map_eq_top_iff]

end Tests

lemma le_span_iff [FiniteDimensional K V] {X : Type} (f : X → V) (S : Set X) (n : ℕ) :
    n ≤ finrank K (Submodule.span K (f '' S)) ↔
      ∃ g : Fin n → X, (∀ i, g i ∈ S) ∧ LinearIndependent K (f ∘ g) := by
  constructor
  · intro h
    obtain ⟨x,hx,_,hli⟩ := Submodule.exists_fun_fin_finrank_span_eq K (f '' S)
    choose g hg he using fun i : Fin n => hx (i.castLE h)
    refine ⟨g,hg,?_⟩
    rw [show f ∘ g = x ∘ Fin.castLE h from funext he]
    exact hli.comp _ (Fin.castLE_injective h)
  · rintro ⟨g,hg,hli⟩
    have hle : Set.range (f ∘ g) ⊆ f '' S := by
      rintro _ ⟨i,rfl⟩
      exact ⟨_,hg i,rfl⟩
    have := Submodule.finrank_mono (Submodule.span_mono (R := K) hle)
    rwa [finrank_span_eq_card hli, Fintype.card_fin] at this

/-- Rank unchanged passing to a field extension (e.g. ℚ ⊆ ℝ). -/
lemma span_dim_extension {d X : Type} [Finite d] (f : X → d → K) (S : Set X) :
    finrank L (Submodule.span L ((fun x => algebraMap K L ∘ f x) '' S)) =
      finrank K (Submodule.span K (f '' S)) := by
  apply eq_of_forall_le_iff
  intro n
  rw [le_span_iff, le_span_iff]
  exact exists_congr fun g => and_congr_right' linearIndependent_algebraMap_comp_iff

/-- For matrix models of tests with coefficients in E, spanning over
E or over L are equivalent. -/
lemma Tests.spans_intermediate {d J : Type} [Fintype d] [Finite J]
    (E : IntermediateField K L) (M : Matrix J d E) (w : J → ℝ) :
    (Tests.ofMatrix K (M.map E.val) w).Spans ↔ Submodule.span E (Set.range M.row) = ⊤ := by
  have he := span_dim_extension (L := L) M.row Set.univ
  rw [Set.image_univ, Set.image_univ] at he
  rw [spans_ofMatrix_iff, Submodule.eq_top_iff_finrank_eq, Submodule.eq_top_iff_finrank_eq,
    finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card, ← he]
  rfl

/-- For joint subspace property, independence over E or L is
equivalent (identified after mapping entries by inclusion). -/
lemma independent_intermediate {d J : Type} [Finite d]
    (E : IntermediateField K L) (M : Matrix J d E) :
    LinearIndependent L (M.map E.val).row ↔ LinearIndependent E M.row :=
  linearIndependent_algebraMap_comp_iff (S := L) (v := M.row)

end LinearAlgebra

namespace TestSystem

variable {K : Type} [Field K] [NumberField K] {S : Marks K}
  {d : Type} [Fintype d] (A : TestSystem S d)

/-- It makes no difference whether the generic bound is phrased for
times that are all nonnegative, vectors that are all nonzero. -/
lemma generic_iff : A.Generic ↔
    ∀ (t : ℕ → ℝ), Tendsto t atTop atTop → (∀ n, 0 ≤ t n) →
      ∀ x : ℕ → d → K, (∀ n, x n ≠ 0) → Escapes K x atTop →
        ∀ s < A.cost ⊤ / Fintype.card d,
          ∀ᶠ n in atTop, s ≤ A.ht (t n) (x n) / t n := by
  refine ⟨fun h t ht _ x hx => h t ht x (Eventually.of_forall hx), ?_⟩
  intro h t ht x hx he s hs
  obtain ⟨n,hn⟩ := eventually_atTop.1 ((ht.eventually (eventually_ge_atTop 0)).and hx)
  have hfn := tendsto_add_atTop_nat n
  have := h _ (ht.comp hfn) (fun i => (hn _ (Nat.le_add_left n i)).1)
    (fun i => x (i+n)) (fun i => (hn _ (Nat.le_add_left n i)).2)
    (fun U hU => hfn.eventually (he U hU)) s hs
  rw [← map_add_atTop_eq_nat n]
  exact this

lemma generic_empty [IsEmpty d] : A.Generic := by
  intro _ _ _ hx
  obtain ⟨n,hn⟩ := hx.exists
  exact (hn (Subsingleton.elim ..)).elim

lemma converges_empty [IsEmpty d] : A.Converges := by
  exact ⟨0, fun _ hi => False.elim (by simp at hi)⟩

end TestSystem

/-! ## Box minima as infima -/

section
variable {X d K : Type} [Field K] [Fintype d]
  {ι : X → d → K} {box : ℝ → ℝ → ℝ → Set X} {γ : ℕ → ℝ}

/-- Infimum formulation of the minimum: D H q is the set of lattice
points with dilation factor q in the real (or archimedean) bounds.
Rank condition equivalently asks for i+1 independent lattice points
by `le_span_iff`. -/
def dilationInf (ι : X → d → K) (D : ℝ → ℝ → Set X) (H : ℝ) (i : ℕ) :=
  sInf {q | 0 < q ∧ i < finrank K (Submodule.span K (ι '' D H q))}

/-- Read `HasBoxMinima` as estimates for the minima. Monotonicity is
the natural one for dilations of these bodies; `hsand` says that
after dilation by a given power (relative to baseline s) the points
are between the power-perturbed point sets of our formulation. -/
lemma HasBoxMinima.dilationInf (h : HasBoxMinima ι box γ)
    (s : ℝ) (D : ℝ → ℝ → Set X)
    (hm : ∀ᶠ H in atTop, MonotoneOn (D H) (Set.Ioi 0))
    (hsand : ∀ r δ : ℝ, 0 < δ → ∀ᶠ H in atTop,
      box H r (-δ) ⊆ D H (H ^ (r-s)) ∧ D H (H ^ (r-s)) ⊆ box H r δ)
    (i : ℕ) (hi : i < Fintype.card d) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ H in atTop, dilationInf ι D H i ∈ Set.Icc (H ^ (γ i - ε - s)) (H ^ (γ i + ε - s)) := by
  obtain ⟨δ,hδ,hpast⟩ := h.past i hi ε hε
  filter_upwards [eventually_gt_atTop 0, hm, hsand (γ i - ε) δ hδ,
    hsand (γ i + ε) δ hδ, hpast] with H hH hmH hl hu hp
  let S := {q | 0 < q ∧ i < finrank K (Submodule.span K (ι '' D H q))}
  have hup : H ^ (γ i + ε - s) ∈ S :=
    ⟨Real.rpow_pos_of_pos hH _, hp.1.trans_le
      (Submodule.finrank_mono (Submodule.span_mono (Set.image_mono hu.1)))⟩
  have hb : H ^ (γ i - ε - s) ∈ lowerBounds S := by
    rintro q ⟨hq,hr⟩
    refine le_of_not_gt fun hgt => ?_
    have : D H q ⊆ box H (γ i - ε) δ :=
      Set.Subset.trans (hmH hq (Real.rpow_pos_of_pos hH _) hgt.le) hl.2
    exact hr.not_ge ((Submodule.finrank_mono (Submodule.span_mono
      (Set.image_mono this))).trans hp.2)
  exact ⟨le_csInf ⟨_,hup⟩ hb, csInf_le ⟨_,hb⟩ hup⟩

end

/-! ## Ratio threshold wording -/

namespace BoxData
open scoped ENNReal

variable {S : Finset Nat.Primes} {d : Type} [Fintype d]
variable (B : BoxData S d)

def threshold : ℝ≥0∞ :=
  sSup {r | ∃ W : Submodule ℚ (d → ℚ), W ≠ ⊥ ∧
    (finrank ℚ W : ℝ≥0∞) / B.rank W = r}

lemma rank_bound (W) :
    B.rank W ≤ Fintype.card d + ∑ _p : S, Fintype.card d :=
  Nat.add_le_add ((Tests.rank_le_dim _).trans (dim_le W))
    (Finset.sum_le_sum (fun _ _ => (Tests.rank_le_dim _).trans (dim_le W)))

lemma threshold_attained [Nonempty d] :
    ∃ W : Submodule ℚ (d → ℚ), W ≠ ⊥ ∧ (finrank ℚ W : ℝ≥0∞) / B.rank W = B.threshold := by
  let R := {r | ∃ W : Submodule ℚ (d → ℚ), W ≠ ⊥ ∧
    (finrank ℚ W : ℝ≥0∞) / B.rank W = r}
  have hf : R.Finite := by
    refine ((Set.finite_Iic (Fintype.card d)).image2
      (fun (a b : ℕ) => (a : ℝ≥0∞) / b)
      (Set.finite_Iic (Fintype.card d + ∑ _p : S, Fintype.card d))).subset ?_
    rintro _ ⟨W,_,rfl⟩
    exact ⟨_, dim_le W, _, B.rank_bound W, rfl⟩
  have hn : R.Nonempty := ⟨_,⊤,top_ne_bot,rfl⟩
  exact hn.csSup_mem hf

omit [Fintype d] in
lemma of_lt_threshold {u : ℝ} (hu : 0 ≤ u) (h : ENNReal.ofReal u < B.threshold) :
    ∃ W, u * B.rank W < finrank ℚ W := by
  rw [threshold, lt_sSup_iff] at h
  obtain ⟨_,⟨W,_,rfl⟩,h⟩ := h
  rw [ENNReal.lt_div_iff_mul_lt (.inr ENNReal.ofReal_ne_top)
    (.inl (ENNReal.natCast_ne_top _))] at h
  refine ⟨W, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mul_nonneg hu (Nat.cast_nonneg _))).mp ?_⟩
  simpa [ENNReal.ofReal_mul hu] using h

lemma of_threshold_lt {u : ℝ} (hu : 0 ≤ u) (h : B.threshold < ENNReal.ofReal u)
    (W : Submodule ℚ (d → ℚ)) (hW : W ≠ ⊥) : (finrank ℚ W : ℝ) < u * B.rank W := by
  have hle : (finrank ℚ W : ℝ≥0∞) / B.rank W ≤ B.threshold := le_sSup (by exact ⟨W,hW,rfl⟩)
  have hd := mt Submodule.finrank_eq_zero.mp hW
  have hh := (ENNReal.div_lt_iff (.inr (Nat.cast_ne_zero.mpr hd))
    (.inl (ENNReal.natCast_ne_top _))).mp (hle.trans_lt h)
  apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Nat.cast_nonneg _)).mp
  simpa [ENNReal.ofReal_mul hu] using hh

end BoxData

/-- Each straight edge of our polygon is exactly on the lower convex
envelope, i.e. at each of its points the ordinate is the maximum
value there of affine minorants of all the data points. -/
lemma IsLowerPolygon.envelope {K d : Type} [Field K] [Fintype d]
    {c : Submodule K (d → K) → ℝ} {γ} (h : IsLowerPolygon c γ)
    {k : ℕ} (hk : k < Fintype.card d) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    IsGreatest
      {y | ∃ s b : ℝ, y = s * (k + a) + b ∧
        ∀ W : Submodule K (d → K), s * finrank K W + b ≤ c W}
      (ordinate γ k + γ k * a) := by
  have he : γ k * k - ordinate γ k = posSum γ (Fintype.card d) (γ k) := by
    rw [eq_posSum_iff hk.le]
    intro i hi
    split
    · exact h.mono hi hk (by omega)
    · exact h.mono hk hi (by omega)
  constructor
  · refine ⟨γ k, -(γ k * k - ordinate γ k), by ring, fun W => ?_⟩
    have := score_le_posSum (h.le W) (γ k)
    rw [score, ← he] at this
    linarith
  · rintro _ ⟨s,b,rfl,hb⟩
    have hm : MonotoneOn (fun i : ℕ => (s * ((i+1 : ℕ) : ℝ) + b) - (s * i + b))
        (Set.Iio (Fintype.card d)) := by
      intro i _ j _ _
      dsimp
      push_cast
      linarith
    have hle (i : ℕ) (hi : i ≤ Fintype.card d) : s * i + b ≤ ordinate γ i :=
      h.maximal (f := fun j => s * j + b) hm hb hi
    have h0 := mul_le_mul_of_nonneg_left (hle k hk.le) (sub_nonneg.mpr ha.2)
    have h1 := mul_le_mul_of_nonneg_left (hle (k+1) hk) ha.1
    rw [ordinate_succ, Nat.cast_add, Nat.cast_one] at h1
    linarith only [h0, h1]

end OAI.NumberTheory.Transcendence.CurvePeriods
