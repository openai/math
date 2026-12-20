module

public import OAI.NumberTheory.ShaAV.Projectivize.Specialization
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-!
# A monomial frame for the function field
-/

@[expose] public section

noncomputable section

namespace SAV.Projectivize.Chart

open Filter Topology MvPolynomial

variable {G : Type} [AddCommGroup G] [TopologicalSpace G]

variable (B : Chart G)

/-- A subfamily of coordinates over which the function field is finite, and
a basis of monomials in coordinates. -/
structure Frame where
  σ : Type
  coord : σ → B.ι
  F : IntermediateField ℂ B.K
  φ : MvPolynomial σ ℂ →ₐ[ℂ] F
  eval_field (p) : (φ p : B.K) = aeval (B.coord ∘ coord) p
  inj : Function.Injective φ
  frac (a : F) : ∃ p q, φ q ≠ 0 ∧ φ q * a = φ p
  I : Type
  [fin : Fintype I]
  basis : Module.Basis I F B.K
  word : I → List B.ι
  basis_eq (i) : basis i = ((word i).map B.coord).prod

attribute [instance] Frame.fin

private lemma coord_span (F : IntermediateField ℂ B.K) :
    IntermediateField.adjoin F (Set.range B.coord) = ⊤ := by
  let L := IntermediateField.adjoin F (Set.range B.coord)
  apply top_unique
  intro x _
  have le : Algebra.adjoin ℂ (Set.range B.coord) ≤ L.toSubalgebra.restrictScalars ℂ :=
    Algebra.adjoin_le (IntermediateField.subset_adjoin F _)
  rw [Algebra.adjoin_range_eq_range_aeval] at le
  obtain ⟨p, q, hq, e⟩ := B.frac x
  have he : x = aeval B.coord p / aeval B.coord q :=
    (eq_div_iff hq).mpr ((mul_comm ..).trans e)
  rw [he]
  exact L.div_mem (le ⟨p, rfl⟩) (le ⟨q, rfl⟩)

private lemma words_basis (F : IntermediateField ℂ B.K)
    (h : ∀ x ∈ Set.range B.coord, IsAlgebraic F x) :
    ∃ (I : Type) (_ : Finite I) (b : Module.Basis I F B.K) (w : I → List B.ι),
      ∀ i, b i = ((w i).map B.coord).prod := by
  have := IntermediateField.finiteDimensional_adjoin (fun x hx => (h x hx).isIntegral)
  rw [B.coord_span] at this
  have : Module.Finite F B.K := .equiv IntermediateField.topEquiv.toLinearEquiv
  obtain ⟨s, hs, hspan, hli⟩ := exists_linearIndependent F
    (Submonoid.closure (Set.range B.coord) : Set B.K)
  rw [← Algebra.adjoin_eq_span,
      ← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic h,
      B.coord_span] at hspan
  have aux (x) (hx : x ∈ Submonoid.closure (Set.range B.coord)) :
      ∃ w : List B.ι, x = (w.map B.coord).prod := by
    induction hx using Submonoid.closure_induction with
    | mem _ hm => obtain ⟨i, rfl⟩ := hm; exact ⟨[i], by simp⟩
    | one => exact ⟨[], rfl⟩
    | mul _ _ _ _ ha hb =>
      obtain ⟨a, rfl⟩ := ha
      obtain ⟨b, rfl⟩ := hb
      exact ⟨a ++ b, by simp⟩
  choose w hw using fun i : s => aux i (hs i.2)
  refine ⟨s, hli.finite,
    .mk hli (by rw [Subtype.range_val, hspan]; exact le_rfl), w, fun i => ?_⟩
  rw [Module.Basis.mk_apply]
  exact hw i

private lemma exists_base :
    ∃ s : Set B.ι, AlgebraicIndepOn ℂ B.coord s ∧
      ∀ i, IsAlgebraic (Algebra.adjoin ℂ (B.coord '' s)) (B.coord i) := by
  obtain ⟨s, hs, hm⟩ :=
    {s | AlgebraicIndepOn ℂ B.coord s}.toFinite.exists_maximal
      ⟨∅, algebraicIndependent_empty_type⟩
  change AlgebraicIndepOn ℂ B.coord s at hs
  refine ⟨s, hs, fun i => ?_⟩
  by_contra hi
  have his : i ∈ s :=
    hm (hs.insert hi) (Set.subset_insert i s) (Set.mem_insert i s)
  exact hi (isAlgebraic_algebraMap
    (⟨_, Algebra.subset_adjoin (Set.mem_image_of_mem _ his)⟩ :
      Algebra.adjoin ℂ (B.coord '' s)))

lemma frame : Nonempty (Frame B) := by
  obtain ⟨s, hs, hm⟩ := B.exists_base
  let y := fun i : s => B.coord i
  change AlgebraicIndependent ℂ y at hs
  let F := IntermediateField.adjoin ℂ (Set.range y)
  have le : Algebra.adjoin ℂ (Set.range y) ≤ F.toSubalgebra :=
    Algebra.adjoin_le (IntermediateField.subset_adjoin ℂ _)
  have h : ∀ x ∈ Set.range B.coord, IsAlgebraic F x := by
    have e : Set.range y = B.coord '' s := by
      change Set.range (B.coord ∘ (Subtype.val : s → _)) = _
      rw [Set.range_comp, Subtype.range_val]
    rw [← e] at hm
    rintro _ ⟨i, rfl⟩
    exact (hm i).tower_top_of_subalgebra_le le
  obtain ⟨I, hI, b, w, hw⟩ := B.words_basis F h
  cases nonempty_fintype I
  rw [Algebra.adjoin_range_eq_range_aeval] at le
  let φ : MvPolynomial s ℂ →ₐ[ℂ] F :=
    (aeval y).codRestrict F.toSubalgebra (fun p => le ⟨p, rfl⟩)
  refine ⟨{
    σ := s
    coord := Subtype.val
    F := F
    φ := φ
    eval_field := fun _ => rfl
    inj := fun _ _ e => hs (congrArg (fun z : F => z.val) e)
    frac := ?_
    I := I
    basis := b
    word := w
    basis_eq := hw
  }⟩
  intro a
  obtain ⟨p, q, e⟩ := (IntermediateField.mem_adjoin_range_iff ℂ y _).mp a.2
  have e' : a = φ p / φ q := Subtype.ext e
  by_cases hq : φ q = 0
  · rw [e', hq, div_zero]
    exact ⟨0, 1, by simp, by simp⟩
  exact ⟨p, q, hq, (mul_comm ..).trans ((eq_div_iff hq).mp e')⟩

end SAV.Projectivize.Chart
