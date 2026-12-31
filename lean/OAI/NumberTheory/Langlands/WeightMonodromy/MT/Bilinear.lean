module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Sound
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Feed

/-!
# Biadditive operations

A fresh shear test transfers to arbitrary states and models via
two differences.
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open EN

variable {G : Geo finiteKit} {A C D : AL} {X : L}

lemma Sees.bilin {p : Em G A} {q : Em G C} {r : Em G D}
    (f : A → C → D)
    (hl : ∀ a b c, f (a + b) c = f a c + f b c)
    (hr : ∀ a b c, f a (b + c) = f a b + f a c)
    (h : Sees r (p.state ⊗ₑ q.state) (fun a => f a.1 a.2))
    {x : State G X} {u v}
    (hu : Sees p x u) (hv : Sees q x v) :
    Sees r x (fun a => f (u a) (v a)) := by
  have i : Sees r (x ⊗ₑ p.state) (fun a => f a.2 (v a.1)) :=
    (hv.fst p.state).diff_feed (h.suffix x) fun _ _ => by rw [hr, add_sub_cancel_left]
  exact hu.diff_feed i fun _ _ => by rw [hl, add_sub_cancel_left]

lemma Model.Read.bilin {B : Bank} [FiniteAPI B.geo]
    {p : Em B.geo A} {q : Em B.geo C} {r : Em B.geo D}
    (f : A → C → D)
    (hl : ∀ a b c, f (a + b) c = f a c + f b c)
    (hr : ∀ a b c, f a (b + c) = f a b + f a c)
    (h : Sees r (p.state ⊗ₑ q.state) (fun a => f a.1 a.2))
    {m : Model B} {u v}
    (hu : m.Read p u) (hv : m.Read q v) :
    m.Read r (fun a => f (u a) (v a)) :=
  hu.yields₂ hv (hu.cyl.map₂ hv.cyl f) fun _ i j => Sees.bilin f hl hr h i j

end OAI.NumberTheory.Langlands.WeightMonodromy.MT
