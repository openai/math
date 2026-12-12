module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.RationalModel
public import OAI.NumberTheory.Transcendence.Geo.Limit.Examples

/-!
# Ring tower for spreading

Compatibility of the directed set in ModelQ with the tower API.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Marked.ModelQ

open OAI.NumberTheory.Transcendence.Spread Filter

variable (k : Type) [Field k] [CharZero k]

@[implicit_reducible] def tower : RingTower (WithTop (ModelQ k)) :=
  RingTower.subalgebras A fun _ _ h => h

variable {k}

lemma tower_top : (tower k).obj ⊤ = CommRingCat.of k := rfl

lemma tower_stage (M : ModelQ k) : (tower k).obj ↑M = CommRingCat.of M := rfl

lemma tower_into {M N : ModelQ k} (e : M ≤ N) :
    ((tower k).map (WithTop.coe_le_coe.mpr e)).hom = into e := rfl

lemma tower_inc (M : ModelQ k) :
    ((tower k).map (i := ↑M) le_top).hom = M.inc := rfl

instance [Nonempty (ModelQ k)] : (tower k).Good :=
  RingTower.good_subalgebras _ _ fun x => by
    obtain ⟨M⟩ := ‹Nonempty (ModelQ k)›
    obtain ⟨N,_,h⟩ := M.exists_rep x
    exact ⟨N,h⟩

instance : Countable (ModelQ k) := by
  cases isEmpty_or_nonempty (ModelQ k)
  · infer_instance
  have : Countable k := countable (Classical.ofNonempty : ModelQ k)
  have inj : Function.Injective (fun M : ModelQ k => M.fg.choose) := by
    intro M N e
    apply M.ext
    rw [← M.fg.choose_spec, ← N.fg.choose_spec]
    exact congrArg (fun s : Finset k => Algebra.adjoin ℚ (s : Set k)) e
  exact inj.countable

end OAI.NumberTheory.Transcendence.PeriodRelations.Marked.ModelQ
