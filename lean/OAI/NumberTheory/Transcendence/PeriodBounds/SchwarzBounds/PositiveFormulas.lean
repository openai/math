module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.SimpleTests
import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.FormulaTranslation

/-!
# Writing pp phrases

Compilation of the restricted pp language. Also API.
 Builds on `DigitWindows.PP`, `SchwarzBounds.LevelReduction`,
`DigitWindows.Panel`; the diagonal map examples unpack in coordinates
as in BoundedObject, DigitPair, WordProof etc.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags LimitStates Filter HodgeBounds MarkedSystems _root_.Topology DigitWindows
open scoped Alphabet

variable [Digit] {S : Scale ℕ} {J : Type} {n : J → Type} [∀ j, Fintype (n j)] {s : PanelSet J}

theorem DoubleExpression.pp {X : Type} [Finite X] {K : ℕ → Region} [S.Brief K]
    {a : ∀ t : Table S n, t.C.Obj (ComplexColumnFamily X K)}
    (h : DoubleExpression s a) : PP Table.C (Uses s) a := by
  induction h with
  | read j box _ use => exact .base (.read j box use)
  | forward f _ _ _ ih =>
    exact .forward f ih (.base (.hot (Few.tag S _ _)))
  | back f _ _ _ ih =>
    exact .back f ih (.base (.cold (Few.tag S _ _)))
  | many f _ _ _ ih =>
    exact .back _ (.packPi fun _ => ih) (.base (.cold (Few.tag S _ _)))

omit [Digit] in
theorem DoubleTestCriterion.of_prerequisites : DoubleTestCriterion := by
  intro _ S J n _ s q h
  cases h with
  | size a =>
    -- Reuse/adapt MooringsProof: Uses.ingredient, Tests.measurement
    refine ⟨.size (a.pp.subst ?_), .size a.pp⟩
    intro _ _ _ _ _ u
    apply PP.base
    cases u with
    | cold e => exact .cold e
    | hot e => exact .hot e
    | read j e _ => exact .read j e

namespace ActsOnBothCopies

variable {X Y Z : Type} {K L M : Region}

lemma comp {f : CTag X K →+ CTag Y L} {g : CTag Y L →+ CTag Z M}
    (hg : ActsOnBothCopies g) (hf : ActsOnBothCopies f) : ActsOnBothCopies (g.comp f) := by
  obtain ⟨g',hg⟩ := hg
  obtain ⟨f',hf⟩ := hf
  refine ⟨g'.comp f', fun x b z => ?_⟩
  simp_rw [AddMonoidHom.comp_apply, hg, hf]

open Groups in
lemma cop [Finite X] (a : Matrix Y X (Word K)) : ActsOnBothCopies (DigitWindows.cop a) := by
  refine ⟨op a, fun x b y => ?_⟩
  let := Fintype.ofFinite X
  simp only [DigitWindows.cop, op_apply, ← mv_eq_mulVec]
  exact mv_dbl ..

lemma copP [Finite X] (K : Region) (a : Matrix Y X ℤ_[Digit.val]) :
    ActsOnBothCopies (DigitWindows.copP K a) := by rw [copP_eq]; exact cop _

lemma copZ [Finite X] (K : Region) (a : Matrix Y X ℤ) :
    ActsOnBothCopies (DigitWindows.copZ K a) := by rw [copZ_eq]; exact cop _

lemma rise (X : Type) (K L : Region) : ActsOnBothCopies (DigitWindows.rise (X × Bool) K L) :=
  ⟨DigitWindows.rise X K L, fun _ _ _ => rfl⟩

lemma fall (X : Type) (K L : Region) : ActsOnBothCopies (DigitWindows.fall (X × Bool) K L) :=
  ⟨DigitWindows.fall X K L, fun _ _ _ => rfl⟩

end ActsOnBothCopies

end OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds
