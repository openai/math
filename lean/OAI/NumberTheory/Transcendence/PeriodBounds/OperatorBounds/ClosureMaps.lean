module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.MetricClosure

/-! Helpers passing to the closures. -/

public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice

variable {ι : Type} [Hot] {C : PriceSystem ι} {X Y Z : Reg ι} {σ : Kind}

lemma Room.Cured.map {x : Room C X} (hx : x.Cured σ) (f : Room C X → Room C Y)
    (c : Continuous f) (h : ∀ x, AmbientLattice.Valid σ x.val → AmbientLattice.Valid σ (f x).val) :
    (f x).Cured σ := by
  unfold Room.Cured
  refine Set.MapsTo.closure ?_ c hx
  exact fun x => h x

lemma Room.Cured.map₂ {x : Room C X} {y : Room C Y}
    (hx : x.Cured σ) (hy : y.Cured σ) (f : Room C X → Room C Y → Room C Z)
    (c : Continuous (Function.uncurry f)) (h : ∀ x y, AmbientLattice.Valid σ x.val →
      AmbientLattice.Valid σ y.val → AmbientLattice.Valid σ (f x y).val) :
    (f x y).Cured σ := by
  have m : (x,y) ∈ closure ({x : Room C X | AmbientLattice.Valid σ x.val} ×ˢ
      {y : Room C Y | AmbientLattice.Valid σ y.val}) := by rw [closure_prod_eq]; exact ⟨hx,hy⟩
  unfold Room.Cured
  refine Set.MapsTo.closure ?_ c m
  exact fun _ p => h _ _ p.1 p.2

lemma Settled.cured {x : Ground C X} (h : Settled σ x) :
    Room.Cured σ (X := X) ⟨x,h.same⟩ := h.choose_spec

end OAI.NumberTheory.Transcendence.PeriodBounds
