module

public import Mathlib.Algebra.Group.Hom.Defs

/-!
# Group-theoretic setup for Mackey restriction

The condition says that `Aᵢ` cover the stabilizer fiber products for a
complete irredundant family of double cosets. Suitable both for ordinary
induction and for tensor induction.
-/

@[expose] public section

namespace OAI.RepresentationTheory.Langlands

variable {G H B : Type*} [Group G] [Group H] [Group B]

/-- Double coset condition for restriction of induction.
No injectivity assumptions required here. -/
structure MackeyCondition (f : H →* G) (g : B →* G) {ι : Type*}
    {A : ι → Type*} [∀ i, Group (A i)]
    (a : ∀ i, A i →* H) (b : ∀ i, A i →* B) (r : ι → G) : Prop where
  comm (i) (x) : g (b i x) * r i = r i * f (a i x)
  surj (z : G) : ∃ i t h, g t * r i = z * f h
  distinct {i j t h} : g t * r i = r j * f h → i = j
  stabilizer {i t h} : g t * r i = r i * f h → ∃ x, b i x = t ∧ a i x = h

end OAI.RepresentationTheory.Langlands
