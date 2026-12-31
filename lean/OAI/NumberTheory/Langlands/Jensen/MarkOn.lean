module

public import OAI.NumberTheory.Langlands.Jensen.Curve
public import OAI.NumberTheory.Langlands.BLine.Box.Test
public import OAI.NumberTheory.Langlands.Rack.Signed

/-!
# Marked and signed families on curves

Predicates on an open set for regular classical families. Formulated
on all box tests contained in the open set; used alongside `Jensen.On`
to get weak subharmonicity results as in Paper 1 calculus:jensen.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Jensen

open Rack BLine

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  {C : Ac} [Tensor C] [Rows C] {A : Row C}

/-- Generators sampled on the box. -/
def sample {S : LMS C} (g : Gens S K) (b : Box K) : Gens S b.Sample :=
  fun A ↦ (fun x : K → S A ↦ fun z : b.Sample ↦ x z) '' g A

structure MarkOn (S : LMS C) (U : Set (BLine K)) (g : Gens S K)
    (x : K → S A) : Prop where
  reg : RegOn U x
  mark {b : Box K} : b.set ⊆ U → ∀ T : b.Test,
    Mark T.test S (sample g b) (fun z ↦ x z)

structure SignedOn (S : LMS C) (U : Set (BLine K)) (g : Gens S K)
    (s : Side) (x : K → S A) : Prop where
  reg : RegOn U x
  signed {b : Box K} : b.set ⊆ U → ∀ T : b.Test,
    Signed T.test S (sample g b) s (fun z ↦ x z)

end OAI.NumberTheory.Langlands.Jensen
