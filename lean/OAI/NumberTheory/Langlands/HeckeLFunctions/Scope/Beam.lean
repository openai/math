module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Dress
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Shift
public import OAI.NumberTheory.Langlands.ScalarRing
public import OAI.NumberTheory.Langlands.WireSys.Act
public import OAI.NumberTheory.Langlands.TimeGroup.Scale

/-!
# Heights on arrows with a scaling action; scores
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Scope

open scoped Ac ENNReal
open FundamentalCurve Filter Topology TimeGroup

variable {C : Ac.{0}} [Tensor C] {S : Scope C} {X Y Z : C}

/-- No point-depth is required of product scores. -/
@[implicit_reducible] def void : Ground where
  K := Unit
  Pt := Empty
  act :=
    { smul := fun _ => id
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  contact := Empty.elim

@[implicit_reducible] def space : Arena void where
  Pt := void.Pt
  inc := id

instance : IsEmpty space.Pt := inferInstanceAs (IsEmpty Empty)
instance : IsEmpty void.Pt := inferInstanceAs (IsEmpty Empty)

abbrev Time := void.Z

structure Beam (S : Scope C) where
  cost : {X Y : C} → S.A X Y → ℝ≥0∞
  action : S.sys.RightAct Time

abbrev Scalars (C : Ac.{0}) [Tensor C] (k : Type) [Field k] :=
  k →+* Mor (tUnit C) (tUnit C)

namespace Beam
variable (b : S.Beam)

abbrev shift (z : Time) : S.Shift S := ⟨b.action.act z⟩
abbrev tr (z) (f : S.A X Y) := (b.shift z).arr f

abbrev height (f : S.A X Y) := (b.cost f).toReal
abbrev rat (f : S.A X Y) := b.cost f ≠ ⊤

structure Valid : Prop where
  map {X Y : C} (f : Mor X Y) : b.cost (S.i.map f) = 0
  add {X Y : C} (f g : S.A X Y) : b.cost (f + g) ≤ b.cost f + b.cost g
  seq {X Y Z : C} (f : S.A X Y) (g : S.A Y Z) :
    b.cost (f ≫ₐ g) ≤ b.cost f + b.cost g
  inv {X Y : C} (e : IsoA (S.i X) (S.i Y)) : b.cost e.inv = b.cost e.hom
  whisker {X Y : C} (f : S.A X Y) (Z : C) (hz : 0 < S.sys.mass Z) :
    b.cost (X := X ⊗ₒ Z) (Y := Y ⊗ₒ Z) (f ▷ₐ S.i Z) =
      b.cost f * ENNReal.ofReal (S.sys.mass Z)
  lsc {X Y : C} {f : ℕ → S.A X Y} {g} (U : Ultrafilter ℕ) :
    Tendsto (fun n => S.graph (f n)) U (𝓝 (S.graph g)) →
      b.cost g ≤ limUnder U (fun n => b.cost (f n))
  cont : b.action.IsContinuous
  fix {X Y : C} (z) {f : S.A X Y} : b.cost f = 0 → b.tr z f = f
  scale {X Y : C} (z) (f : S.A X Y) :
    b.cost (b.tr z f) = ENNReal.ofReal (TimeGroup.scale z) * b.cost f

abbrev score : Scores space (S.A X Y) where
  rat := b.rat
  rank := S.rank
  height := b.height
  tr := b.tr
  depth := Empty.elim
  q := Empty.elim
  tan := Empty.elim

variable {k : Type} [Field k] (k₀ : Scalars C k)

abbrev dress : S.Dress space k where
  scalar a X := S.i.map (tScalar (k₀ a) X)
  score := b.score
  rank_eq _ := rfl

abbrev W := (b.dress k₀).W

theorem clear_iff {f : S.A X Y} :
    b.score.Clear f ↔ b.cost f = 0 := by
  constructor
  · intro h
    exact ((ENNReal.toReal_eq_zero_iff _).mp h.ht).resolve_right h.rat
  · intro h
    constructor
    · show b.cost f ≠ ⊤; simp [h]
    · show b.height f = 0; simp [height, h]

theorem le_iff {f : S.A X Y} {r : ℝ} (hr : 0 ≤ r) :
    b.cost f ≤ ENNReal.ofReal r ↔ b.rat f ∧ b.height f ≤ r := by
  constructor
  · intro h
    exact ⟨(h.trans_lt ENNReal.ofReal_lt_top).ne,
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hr)⟩
  · rintro ⟨hf, h⟩
    exact (ENNReal.ofReal_toReal hf).symm.le.trans (ENNReal.ofReal_le_ofReal h)

end Beam

end OAI.NumberTheory.Langlands.HeckeLFunctions.Scope
