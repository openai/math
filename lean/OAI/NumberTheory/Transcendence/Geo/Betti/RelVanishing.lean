module

public import OAI.NumberTheory.Transcendence.Geo.Betti.PullH
import OAI.NumberTheory.Transcendence.Geo.Cx.Cart
import OAI.NumberTheory.Transcendence.Geo.Cx.QisoLE

/-! # Relative cohomology vanishing and squares
-/

public section

namespace OAI.NumberTheory.Transcendence.Betti

open Function

variable {R : Type} [Ring R] {X D Y E : Type} [TopologicalSpace X] [TopologicalSpace D]
  [TopologicalSpace Y] [TopologicalSpace E] {u : C(D, X)} {v : C(E, Y)}
  {f : C(X, Y)} {g : C(D, E)} {i j : ℤ}

lemma relCohom_zero_iff (h : i+1=j) :
    Subsingleton (relCohom R u j) ↔ Surjective (pullH R u i) ∧ Injective (pullH R u j) :=
  Cx.fiber.H_zero_iff h _

lemma doubleRelative_zero_iff (w : f.comp u = v.comp g) (h : i+1=j) :
    Subsingleton ((Cx.fiber (relPull R _ _ _ _ w)).H j) ↔
    Surjective (relPullH R _ _ _ _ w i) ∧ Injective (relPullH R _ _ _ _ w j) :=
  Cx.fiber.H_zero_iff h _

lemma relPullH_mate (w : f.comp u = v.comp g) (h : i+1=j) :
    (Surjective (relPullH R _ _ _ _ w i) ∧ Injective (relPullH R _ _ _ _ w j)) ↔
    (Surjective (relPullH R _ _ _ _ w.symm i) ∧ Injective (relPullH R _ _ _ _ w.symm j)) := by
  rw [← doubleRelative_zero_iff _ h, ← doubleRelative_zero_iff _ h]
  have s : (pull R u).comp (pull R f) = (pull R g).comp (pull R v) := by
    rw [← pull_comp, w, pull_comp]
  exact ⟨fun _ => (Cx.fiber.qiso_swap s j).2.subsingleton,
    fun _ => (Cx.fiber.qiso_swap s j).1.subsingleton⟩

end OAI.NumberTheory.Transcendence.Betti
