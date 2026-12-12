module

public import OAI.NumberTheory.Transcendence.Geo.Betti.PullH
import OAI.NumberTheory.Transcendence.Geo.Cx.Cart

/-! # Long exact sequence of a triple
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Betti

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  (R : Type) [Ring R] {i j : ℤ}
  (u : C(Z, Y)) (v : C(Y, X)) (w : C(Z, X)) (e : v.comp u = w)

/-- Long exact sequence of a triple. -/
theorem relTriple (A : Type) [AddCommGroup A] (e : v.comp u = w) :
    Cx.LES
      (relPull A w v (.id X) u e.symm).H
      (relPull A u w v (.id Z) e).H
      (fun _ _ h => (Cx.fiber.δ (pull A v) h).comp ((Cx.fiber.π (pull A u)).H _)) := by
  simp only [relPull, pull_id]
  exact Cx.fiber.triple (by rw [← pull_comp, e])

lemma exact_relPull_relPull (i : ℤ) :
    Function.Exact
      (relPullH R w v (.id X) u e.symm i)
      (relPullH R u w v (.id Z) e i) :=
  (relTriple u v w R e).mid i

lemma exact_relPull_boundary (h : i+1=j) :
    Function.Exact
      (relPullH R u w v (.id Z) e i)
      (δH R v h ∘ₗ πH R u i) :=
  (relTriple u v w R e).right h

lemma exact_boundary_relPull (h : i+1=j) :
    Function.Exact
      (δH R v h ∘ₗ πH R u i)
      (relPullH R w v (.id X) u e.symm j) :=
  (relTriple u v w R e).left h

end OAI.NumberTheory.Transcendence.Betti
