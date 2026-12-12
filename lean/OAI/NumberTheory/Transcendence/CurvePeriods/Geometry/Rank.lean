module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.RankBasics

/-! # Ranks and costs

Identifications of `Tests.rank` (dimension of span of rows)
with matrix rank and dimension of the span of the test-map range (in `RankBasics`).
The principal cost identity is `cost_append_uniform`. We also give
lower bounds via short independent families in the flag.

Finally, application to the common-rate box law (`CriticalBoxTheorem`)
via `IntegralBoxTheorem`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Module Function
namespace Tests

variable {K L V W X : Type} [Field K] [Field L] [Algebra K L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup X] [Module K X] {J d : Type}

variable {A B : Tests K L V}

/-! ## Short independent systems -/

variable [FiniteDimensional K V]

lemma le_cost_of_independent [Fintype J] (h : A.Spans) (h0 : A.flag 0 = ⊤)
    {x : J → V →ₗ[K] L} {w : J → ℝ} (hli : LinearIndependent L x)
    (hw : ∀ i, x i ∈ A.flag (w i)) :
    ∑ i, w i ≤ A.cost := by
  obtain ⟨I, _, b, hb⟩ := exists_sum_basis hli
  have hc : Fintype.card (J ⊕ I) = finrank K V := by
    rw [← finrank_eq_card_basis b, finrank_linearMap_self]
  have hmem : ∀ i, b i ∈ A.flag (Sum.elim w (fun _ => 0) i) := by
    rintro (i|i)
    · rw [hb]; exact hw i
    · rw [Sum.elim_inr,h0]; trivial
  simpa [Fintype.sum_sum_type] using le_cost_of_mem_flag h hc b.linearIndependent hmem

/-- The rank in a filtration step is the number of greedy basis elements
in that step. -/
lemma Optimal.finrank_flag [Fintype J] {r : J → A.ι} (h : A.Optimal r) (s : ℝ) :
    finrank L (A.flag s) = Fintype.card {i // s ≤ A.wt (r i)} := by
  let I := {i // s ≤ A.wt (r i)}
  let x := (A.row ∘ r) ∘ (Subtype.val : I → _)
  have hx : LinearIndependent L x := h.isBasis.2.comp _ Subtype.val_injective
  have he : A.flag s = Submodule.span L (Set.range x) := by
    apply le_antisymm
    · have h1 : A.flag s ≤ (A.sub r).flag s := fun _ hℓ => h.pulls.mem hℓ
      exact h1.trans (flag_le_iff.mpr fun i hi => Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨i,hi⟩,rfl⟩
      exact row_mem_flag_of_le hi
  rw [he, finrank_span_eq_card hx]

lemma Spans.cost_binary (h : A.Spans) {u : ℝ} (hu : 0 ≤ u)
    (hw : ∀ i, A.wt i = u ∨ A.wt i = 0) :
    A.cost = u * finrank L (A.flag u) := by
  obtain ⟨r,hr⟩ := h.exists_optimal
  rw [← hr.sum_eq, hr.finrank_flag,
    ← Fintype.sum_subtype_add_sum_subtype (fun i => u ≤ A.wt (r i))]
  have h1 : ∀ i : {i // u ≤ A.wt (r i)}, A.wt (r i) = u := by
    rintro ⟨i,hi⟩
    exact le_antisymm ((hw _).elim (fun e => e.le) (fun e => e.le.trans hu)) hi
  have h0 : ∀ i : {i // ¬ u ≤ A.wt (r i)}, A.wt (r i) = 0 := by
    rintro ⟨i,hi⟩
    exact (hw _).resolve_left (fun e => hi e.ge)
  simp_rw [h1,h0]
  simp [mul_comm]

lemma cost_append_uniform (hb : B.Spans) {u : ℝ} (hu : 0 ≤ u)
    (hw : ∀ i, A.wt i = u) (h0 : ∀ i, B.wt i = 0) :
    (A.append B).cost = u * A.rank := by
  have hbin : ∀ i, (A.append B).wt i = u ∨ (A.append B).wt i = 0 := by
    rintro (i|i)
    · exact .inl (hw i)
    · exact .inr (h0 i)
  rw [(hb.append_left A).cost_binary hu hbin]
  rcases hu.eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul]
  have : (A.append B).flag u = Submodule.span L (Set.range A.row) := by
    apply le_antisymm
    · apply flag_le_iff.mpr
      rintro (i|i) hi
      · exact Submodule.subset_span ⟨i,rfl⟩
      · exact (h.not_ge (hi.trans (h0 i).le)).elim
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact row_mem_flag_of_le (A := A.append B) (i := Sum.inl i) (hw i).ge
  rw [this]
  rfl

lemma le_cost_append [Fintype J] (h : B.Spans) (h0 : ∀ i, 0 ≤ B.wt i)
    {r : J → A.ι} (hli : LinearIndependent L (A.row ∘ r)) :
    ∑ i, A.wt (r i) ≤ (A.append B).cost := by
  have hf : (A.append B).flag 0 = ⊤ := by
    refine top_unique (h.ge.trans (Submodule.span_le.mpr ?_))
    rintro _ ⟨j,rfl⟩
    exact row_mem_flag_of_le (A := A.append B) (i := Sum.inr j) (h0 j)
  exact le_cost_of_independent (h.append_left A) hf hli
    (fun i => (A.append B).row_mem_flag (Sum.inl (r i)))

lemma Spans.cost_le_sum [Fintype A.ι] (h : A.Spans) (h0 : ∀ i, 0 ≤ A.wt i) :
    A.cost ≤ ∑ i, A.wt i := by
  classical
  obtain ⟨r,hr⟩ := h.exists_optimal
  rw [← hr.sum_eq, ← Finset.sum_image hr.isBasis.injective.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => h0 i)

lemma cost_append_le_sum [Fintype A.ι] (h : B.Spans) (h0 : ∀ i, B.wt i = 0) (hw : ∀ i, 0 ≤ A.wt i) :
    (A.append B).cost ≤ ∑ i, A.wt i := by
  let := Fintype.ofFinite B.ι
  let : Fintype (A.append B).ι := inferInstanceAs (Fintype (A.ι ⊕ B.ι))
  have hw' : ∀ i, 0 ≤ (A.append B).wt i := by
    rintro (i|i)
    · exact hw i
    · exact (h0 i).ge
  refine ((h.append_left A).cost_le_sum hw').trans ?_
  change ∑ i, Sum.elim A.wt B.wt i ≤ _
  simp [Fintype.sum_sum_type, h0]

lemma cost_append_coords_uniform {d : Type} [Finite d] {A : Tests K L (d → K)}
    {u : ℝ} (hu : 0 ≤ u) (hw : ∀ i, A.wt i = u) (U : Submodule K (d → K)) :
    ((A.append (coords K L d)).restrict U).cost = u * (A.restrict U).rank := by
  rw [append_restrict]
  exact cost_append_uniform ((coords_spans K L d).restrict U) hu hw (fun _ => rfl)

end Tests

/-! ## Common-rate threshold and count -/

open Filter

namespace BoxData
variable {S : Finset Nat.Primes} {d : Type} [Fintype d]
variable {B : BoxData S d} {u : ℝ}

lemma Uniform.cost_eq (hw : B.Uniform u) (hu : 0 ≤ u) :
    B.cost = fun U => u * B.rank U := by
  funext U
  unfold cost rank
  rw [Tests.cost_append_coords_uniform hu hw.1, Nat.cast_add, mul_add, Nat.cast_sum, Finset.mul_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun p _ => Tests.cost_append_coords_uniform hu (hw.2 p) U)

lemma cost_bot (B : BoxData S d) : B.cost ⊥ = 0 := by
  unfold cost
  rw [((Tests.coords_spans _ _ _).append_left _).cost_bot, zero_add]
  exact Finset.sum_eq_zero fun _ _ => ((Tests.coords_spans _ _ _).append_left _).cost_bot

omit [Fintype d] in
lemma cast_zero : cast (d := d) 0 = 0 := by ext; simp [cast]

omit [Fintype d] in
lemma cast_injective : Injective (cast (d := d)) :=
  fun _ _ h => funext fun i => Int.cast_injective (α := ℚ) (congrFun h i)

lemma zero_mem (B : BoxData S d) {H : ℝ} (hH : 0 ≤ H) (s e : ℝ) : 0 ∈ B.box H s e := by
  simp [box, cast_zero, Real.rpow_nonneg hH]

lemma box_mono (B : BoxData S d) {H : ℝ} (hH : 1 ≤ H) {s e s' e' : ℝ}
    (hs : s + e ≤ s' + e') (he : e ≤ e') : B.box H s e ⊆ B.box H s' e' := by
  rintro _ ⟨hx,hr,hp⟩
  exact ⟨hx.trans (Real.rpow_le_rpow_of_exponent_le hH hs),
    fun i => (hr i).trans (Real.rpow_le_rpow_of_exponent_le hH (by linarith)),
    fun p i => (hp p i).trans (Real.rpow_le_rpow_of_exponent_le hH (by linarith))⟩

lemma finite_box (B : BoxData S d) (H s e : ℝ) : (B.box H s e).Finite :=
  (isCompact_closedBall 0 (H ^ (s + e))).finite_of_discrete.subset
    fun _ hx => mem_closedBall_zero_iff.mpr hx.1

lemma mono_relax (B : BoxData S d) {H : ℝ} (hH : 1 ≤ H) (s : ℝ) :
    Monotone (B.box H s) :=
  fun _ _ he => B.box_mono hH (by linarith) he

lemma Conclusions.count (h : B.Conclusions) (s : ℝ) :
    ∃ W, IsLargest B.cost s W ∧ HasCount (fun H => B.box H s) (score B.cost s W) := by
  obtain ⟨_, _, hf, _⟩ := h.polygon
  obtain ⟨W,hW⟩ := hf s
  exact ⟨W,hW.toIsLargest,by simpa using hW.count⟩

lemma Conclusions.below (h : B.Conclusions) {s : ℝ} {U}
    (hU : 0 < score B.cost s U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ H in atTop, ∃ x ∈ B.box H s (-δ), x ≠ 0 := by
  obtain ⟨W, hw, hc⟩ := h.count s
  have hw' := hU.trans_le (hw.le U)
  obtain ⟨δ,hδ,hc⟩ := hc _ (half_pos hw')
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hc, eventually_gt_atTop 1] with H hcH hH
  by_contra! hh
  have hl := (hcH _ Set.Subset.rfl (B.mono_relax hH.le s (by linarith))).2.1
  have : B.box H s (-δ) = {0} :=
    Set.Subset.antisymm (fun _ hx => hh _ hx)
      (Set.singleton_subset_iff.mpr (B.zero_mem (by linarith) _ _))
  rw [this, Set.ncard_singleton, Nat.cast_one] at hl
  exact (Real.one_lt_rpow hH (sub_pos.mpr (half_lt_self hw'))).not_ge hl

lemma Conclusions.critical (h : B.Conclusions) (hu : 0 ≤ u) (hw : B.Uniform u) :
    B.Critical u := by
  constructor
  · simpa [score, hw.cost_eq hu] using h.count 1
  · rintro ⟨U,hU⟩
    apply h.below (U := U)
    simpa [score, hw.cost_eq hu] using hU
  · intro hall
    apply h.only_zero
    simpa [hw.cost_eq hu] using hall

end BoxData

/-- Common-rate box law from integral box theorem. -/
theorem CriticalBoxTheorem.assemblyStep : IntegralBoxTheorem → CriticalBoxTheorem := by
  intro H S E D iq d _ B hB u hu hw
  exact (H iq hB).critical hu.le hw

end OAI.NumberTheory.Transcendence.CurvePeriods
