module

public import OAI.NumberTheory.Vojta.Comparison.LocalOrder
public import OAI.NumberTheory.Vojta.Geometry.AlgebraicPoint.TruncatedInequality
import OAI.NumberTheory.Vojta.Geometry.Comparison.HeightCharacterization
import OAI.NumberTheory.Vojta.Geometry.Height.HeightAndCounting

/-! # Weil heights in arbitrary stalk coordinates -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Comparison

open Geometry (cvHeights weilTheorem IsWeilHeight)

attribute [local instance] FieldOfDefinition.num

variable {k : Type} [Field k] [NumberField k] {X : Scheme.{0}} [IsIntegral X]
variable {π : X ⟶ sp k} [IsProper π] {L : X.Line} {M : X.Modules}

/-- A fixed model, stalk coordinates and metric determine a Weil height up to bounded error. -/
lemma Represents.weil_iff_bounded_difference (h : Represents L M)
    (m : Model π M) (b : StalkCoordinates M) (H : Hermitian π b) (f : AlgPt π → ℝ) :
    IsWeilHeight L (f ∘ points.symm) ↔
      ∃ C : ℝ, ∀ x : AlgPt π, ∀ P : FieldOfDefinition x, |f x - formula m b H P.desc 1| ≤ C := by
  let g : AlgPt π → ℝ := fun x => formula m b H (field x).desc 1
  have hg : IsWeilHeight L (g ∘ points.symm) := by
    obtain ⟨L', e, rfl⟩ := present_coords h.line b
    obtain ⟨c⟩ := chart m e
    have h' : Represents L' M := ⟨e⟩
    refine (weilTheorem π).iso ⟨c.rep, metric e H, 0, fun x => ?_⟩ (h'.isomorphic h)
    exact abs_nonpos_iff.mpr (sub_eq_zero.mpr (c.formula_eq H _ _ one_ne_zero))
  rw [(weilTheorem π).iff hg]
  refine exists_congr fun C => ⟨fun h x P => ?_, fun h x => h (points.symm x) _⟩
  rw [(fieldOfDefinition_subsingleton x).elim P (field x)]
  exact h (points x)

lemma exists_metric (π : X ⟶ sp k) [IsProper π] (h : IsLine M) (b : StalkCoordinates M) :
    Nonempty (Hermitian π b) := by
  obtain ⟨L, e, rfl⟩ := present_coords h b
  obtain ⟨H⟩ := (cvHeights π).metric L
  exact ⟨hermitian π e H⟩

lemma Represents.weil (h : Represents L M) {f : AlgPt π → ℝ} :
    Weil M f ↔ IsWeilHeight L (f ∘ points.symm) := by
  refine ⟨fun ⟨m, b, H, hf⟩ => (h.weil_iff_bounded_difference m b H f).mpr hf, fun hf => ?_⟩
  obtain ⟨m, _⟩ := strict_model π h.line
  obtain ⟨b⟩ := (lineFacts X).coords M h.line
  obtain ⟨H⟩ := exists_metric π h.line b
  exact ⟨m, b, H, (h.weil_iff_bounded_difference m b H f).mp hf⟩

theorem Represents.weilFacts (π : X ⟶ sp k) [IsProper π] (h : Represents L M) :
    WeilFacts π M where
  model := strict_model π h.line
  hermitian := exists_metric π h.line
  orders m b _ _ _ _ x := by
    obtain ⟨_, e, rfl⟩ := present_coords h.line b
    obtain ⟨c⟩ := chart m e
    exact c.orderFacts x
  exactHeight m b H := by
    obtain ⟨_, e, rfl⟩ := present_coords h.line b
    obtain ⟨c⟩ := chart m e
    obtain ⟨f, _, hf⟩ := (cvHeights π).exactHeight c.rep (metric e H)
    exact ⟨f, fun x a ha => (c.formula_eq H x a ha).trans (hf _ a ha)⟩
  height := by
    obtain ⟨f, hf⟩ := (weilTheorem π).exists_height L
    exact ⟨f ∘ points, h.weil.mpr hf⟩
  bounded f g hf hg := by
    obtain ⟨C, h⟩ := ((weilTheorem π).iff (h.weil.mp hg) _).mp (h.weil.mp hf)
    exact ⟨C, fun x => h (points x)⟩
  iso _ e _ hf := (h.trans e).weil.mpr (h.weil.mp hf)

theorem arithmetic (π : X ⟶ sp k) [IsProper π] : ArithmeticFacts π := by
  refine arithmeticOfWeil π fun M h => ?_
  obtain ⟨_, h⟩ := isLine_iff_exists_representation.mp h
  exact h.weilFacts π

end OAI.NumberTheory.Vojta.Comparison
