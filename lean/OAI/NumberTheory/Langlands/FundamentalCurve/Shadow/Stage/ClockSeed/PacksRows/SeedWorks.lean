module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.ClockSeed.ClockCore
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.ClockWorks
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.ClockSeed.ClockPath

/-!
# From packing of a unary clock seed to its fresh-mask property
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage
open Forms

variable {k W : Type} [CommRing k] {P : Pool W} {M : Type} {d : M → Model k P}

namespace ClockSeed

variable {B : Stage d} (C : B.ClockSeed)

/-- Packing at moved masks away from the exceptional row. -/
def PacksRows (height : B.Chart → ℝ) : Prop :=
  ∀ (r : B.Rows) (I : Finset P.I), r C.row ∉ I →
    ∀ (a : ℕ → B.Chart) (w : ℕ → ℝ) (d : ℝ),
      (∀ n, a n ∈ B.word I) → (∀ n, 1 ≤ w n) →
      (∀ n, height (a n) ≤ d * w n) →
      (C.clock.mask.map (B.rowMap r).toRingHom).Packs a w

variable {C} {height : B.Chart → ℝ} (h : C.PacksRows height)
include h

theorem PacksRows.compare : C.Packs (.refl B) (.refl B) := by
  have any (r : B.Rows) (I) (hi : r C.row ∉ I) (a : ℕ → B.Chart)
      (ha : ∀ n, a n ∈ B.word I) :
      (C.atRecord (.refl B) r).mask.Packable a :=
    ⟨_, h r I hi a (fun n => max 1 (height (a n))) 1 ha (fun _ => le_max_left _ _)
      (fun n => by rw [one_mul]; exact le_max_right _ _)⟩
  exact {
    powers r I hi b hb := any r I hi _ (fun _ => pow_mem hb _)
    cross r _ _ I hi ha := any r I hi _ ha }

theorem PacksRows.works : B.ClockWorks height C.clock := by
  have id : C.clock.map (B.rowMap 1).toRingHom = C.clock := by
    have he : (B.rowMap 1).toRingHom = RingHom.id B.Chart :=
      RingHom.ext (fun _ => B.rowMap_one _)
    rw [he, Clock.map_id]
  refine ⟨fun r h₁ h₂ => ?_, fun I => ?_⟩
  · have hp := C.rowPath h.compare 1 r
      (fun p => by rw [B.rowMap_one]; exact h₁ p)
      (fun p => by rw [B.rowMap_one]; exact h₂ p)
    rwa [id] at hp
  · obtain ⟨r,hr,he,hi⟩ := C.fresh h.compare (1 : B.Rows) I.countable_toSet
    change C.atRecord (.refl B) (1 : B.Rows) = C.clock at id
    rw [id] at hr he
    exact ⟨_, Relation.ReflTransGen.single he, hr, h r I hi⟩

end ClockSeed
end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage
