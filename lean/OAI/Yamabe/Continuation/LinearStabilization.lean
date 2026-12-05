module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import OAI.Analysis.Fredholm.CompactOperators

namespace OAI

/-!
# Linear stabilization
-/

public section
noncomputable section

namespace Yamabe.Continuation.StratumInduction.Lifting

open Set Filter Topology

variable {I X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private theorem expand_image (p : I → Y)
    (hd : Dense (Submodule.span ℝ (range p) : Set Y))
    {Z : Type} [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z]
    [IsTopologicalAddGroup Z] [ContinuousSMul ℝ Z] [T2Space Z]
    [FiniteDimensional ℝ Z] (q : Y →L[ℝ] Z) :
    ∃ (J : Type) (_ : Fintype J) (is : J → I)
      (b : J → Y →L[ℝ] ℝ),
      ∀ y, q (∑ j, b j y • p (is j)) = q y := by
  let Q := q.rangeRestrict
  let S := Submodule.span ℝ (range (fun i => Q (p i)))
  have h : ⊤ ≤ S := by
    rintro ⟨_, y, rfl⟩ _
    have h : Submodule.span ℝ (range p) ≤ S.comap Q.toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨i, rfl⟩
    exact closure_minimal (t := Q ⁻¹' S) h
      (S.closed_of_finiteDimensional.preimage Q.continuous) (hd y)
  obtain ⟨J, b, hb⟩ : ∃ (J : Type) (b : Module.Basis J ℝ q.range),
      ∀ j, ∃ i, Q (p i) = b j :=
    ⟨_, Module.Basis.ofSpan h, fun j => Module.Basis.ofSpan_subset h (mem_range_self j)⟩
  let := FiniteDimensional.fintypeBasisIndex b
  choose is his using hb
  refine ⟨J, inferInstance, is, fun j => (b.coord j).toContinuousLinearMap ∘L Q, fun y => ?_⟩
  have h : Q (∑ j, b.repr (Q y) j • p (is j)) = Q y := by
    simp only [map_sum, map_smul, his]
    exact b.sum_repr _
  exact congrArg Subtype.val h

/-- Finite stabilization modulo a Fredholm augmentation.
`L` a Fredholm operator whose projection is the linearized defect `A`.
Then `A`, augmented with finitely many extra columns from a set with dense span,
admits a bounded right inverse. -/
theorem stabilize_projected [CompleteSpace X] [CompleteSpace Z]
    (L : X →L[ℝ] Z) (hL : L.IsFredholm)
    (π : Z →L[ℝ] Y) (e : Y →L[ℝ] Z) (he : ∀ y, π (e y) = y)
    (p : I → Y) (hd : Dense (Submodule.span ℝ (range p) : Set Y)) :
    ∃ (J : Type) (_ : Fintype J) (is : J → I)
      (R : Y →L[ℝ] X) (b : J → Y →L[ℝ] ℝ),
      ∀ y, π (L (R y)) + ∑ j, b j y • p (is j) = y := by
  have := hL.cok_finiteDimensional
  have := hL.isClosed_range
  let q := L.range.mkQL ∘L e
  obtain ⟨J, hJ, is, b, hb⟩ := expand_image (Z := Z ⧸ L.range) p hd q
  obtain ⟨R, hR⟩ := hL.exists_regular
  let F := ContinuousLinearMap.id ℝ Y - ∑ j, (b j).smulRight (p (is j))
  refine ⟨J, hJ, is, R ∘L e ∘L F, b, fun y => ?_⟩
  have hz : q (F y) = 0 := by
    simp only [F, sub_apply, sum_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
    rw [map_sub, hb, sub_self]
  obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero L.range).mp hz
  have h : L (R (e (F y))) = e (F y) := hx ▸ hR x
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h, he]
  simp [F]

/-- Version with a possibly larger domain for `A` and a compact correction. -/
theorem stabilize_augmented {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace X] [CompleteSpace Z]
    (A : W →L[ℝ] Y) (i : X →L[ℝ] W)
    (L : X →L[ℝ] Z) (hL : L.IsFredholm)
    (π : Z →L[ℝ] Y) (e : Y →L[ℝ] Z) (he : ∀ y, π (e y) = y)
    (h : ∀ x, π (L x) = A (i x))
    (p : I → Y) (hd : Dense (Submodule.span ℝ (range p) : Set Y))
    (K : W →L[ℝ] Y) (hK : IsCompactOperator K) :
    ∃ (J : Type) (_ : Fintype J) (is : J → I)
      (R : Y →L[ℝ] W) (b : J → Y →L[ℝ] ℝ),
      ∀ y, A (R y) + K (R y) + ∑ j, b j y • p (is j) = y := by
  have hL' : (L + e ∘L K ∘L i).IsFredholm :=
    hL.add_compact ((hK.comp_clm i).clm_comp e)
  obtain ⟨J, hJ, is, R, b, hb⟩ := stabilize_projected _ hL' π e he p hd
  exact ⟨J, hJ, is, i ∘L R, b, fun y => by simpa [h, he] using hb y⟩

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  (f : P × X → Y) (p : P) (x : X)

theorem partial_right (hf : DifferentiableAt ℝ f (p, x)) :
    fderiv ℝ (fun x' => f (p, x')) x =
      fderiv ℝ f (p, x) ∘L ContinuousLinearMap.inr ℝ P X :=
  (hf.hasFDerivAt.comp x
    ((hasFDerivAt_const p x).prodMk (hasFDerivAt_id x))).fderiv

theorem compact_partial [FiniteDimensional ℝ P]
    (hf : DifferentiableAt ℝ f (p, x))
    (hc : IsCompactOperator (fderiv ℝ (fun x' => f (p, x')) x)) :
    IsCompactOperator (fderiv ℝ f (p, x)) := by
  rw [partial_right _ _ _ hf] at hc
  let fst := ContinuousLinearMap.fst ℝ P X
  let snd := ContinuousLinearMap.snd ℝ P X
  let A := fderiv ℝ f (p, x) ∘L ContinuousLinearMap.inl ℝ P X
  let B := fderiv ℝ f (p, x) ∘L ContinuousLinearMap.inr ℝ P X
  have e : fderiv ℝ f (p, x) = A ∘L fst + B ∘L snd := by
    apply ContinuousLinearMap.ext
    rintro ⟨dp, dx⟩
    simp [A, B, fst, snd, ← map_add]
  rw [e]
  exact ((isCompactOperator_of_locallyCompactSpace_dom fst).clm_comp A).add
    (hc.comp_clm snd)

end Yamabe.Continuation.StratumInduction.Lifting

end

end

end OAI
