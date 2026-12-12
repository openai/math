module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads
public import OAI.NumberTheory.Transcendence.Geo.Limit.Rings

/-!
# Spreading via a sequence of desks

A `SpreadSequence` is just a schedule, as in `Desk.schedule`. Construct its
ring tower with apex `K` (compare `PeriodRelations.Marked.ModelTower`).
This supplies a way to spread with a prescribed starting desk.

Note the stages in the tower indexed by `ℕ` (adjoining `⊤`).
`obj` and `map` compute definitionally. As usual, one can use
`attribute [local implicit_reducible] WithTop.recTopCoe` if needed.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open CategoryTheory Spread

structure SpreadSequence (K : IntermediateField ℚ ℂ) where
  D : ℕ → Desk K
  mono : Monotone D
  cover : ∀ x, ∃ i a, (D i).val a = x

variable {K : IntermediateField ℚ ℂ}

theorem Desk.filer [Calendar] (D : Desk K) : ∃ F : SpreadSequence K, F.D 0 = D := by
  obtain ⟨f,h,m,c⟩ := D.schedule
  exact ⟨⟨f,m,c⟩, h⟩

namespace SpreadSequence

variable (F : SpreadSequence K)

@[implicit_reducible] def stages : RingTower ℕ where
  obj i := CommRingCat.of (F.D i).A
  map h := CommRingCat.ofHom (Desk.arrow (F.mono h)).ψ
  map_refl i := by rw [Desk.arrow_refl]; rfl
  map_comp h k := by rw [Desk.arrow_trans (F.mono h) (F.mono k)]; rfl

@[implicit_reducible] def tower : RingTower (WithTop ℕ) :=
  F.stages.withTop (A := CommRingCat.of K)
    (fun i => CommRingCat.ofHom (F.D i).val)
    (fun _ _ h => CommRingCat.hom_ext (Desk.val_comp (F.mono h)))

instance : F.tower.Good := by
  apply RingTower.good_withTop
  · exact F.cover
  · intro i a b e
    obtain rfl := (F.D i).inj e
    exact ⟨i, le_rfl, rfl⟩

lemma obj_coe (i : ℕ) :
    F.tower.obj (↑i) = CommRingCat.of (F.D i).A := rfl

lemma obj_top :
    F.tower.obj ⊤ = CommRingCat.of K := rfl

lemma map_coe {i j : ℕ} (h : i ≤ j) :
    (F.tower.map (WithTop.coe_le_coe.mpr h)).hom = (Desk.arrow (F.mono h)).ψ := rfl

lemma map_top (i : ℕ) :
    (F.tower.map (i := ↑i) le_top).hom = (F.D i).val := rfl

end SpreadSequence

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
