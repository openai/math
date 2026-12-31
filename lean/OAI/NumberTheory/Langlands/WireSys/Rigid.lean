module

public import OAI.NumberTheory.Langlands.WireSys.Effective

/-!
# Testing effectiveness with continuous observables

A cocycle is `Rigid` if no nonconstant continuous real-valued observable
of a splitting can have all its left translates downstairs. This intermediate
condition is only used in the proof of effectiveness; we mean rigidity in
the sense of no symmetry breaking, not absence of automorphisms.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WireSys
open scoped Ac

variable {C : Ac} [Tensor C] (S : WireSys C)
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]

def Rigid (X : C) (p : S.Label (X ⊗ₒ X) G) : Prop :=
  ∀ {T : WireSys C} [T.Independent] [T.Attained]
    (f : S.Emb T) {u : T.Label X G},
    T.Splits X (f.label p) u →
    ∀ (c : G → ℝ) (hc : Continuous c),
    (∀ a : G, f.range.HasLabel (u.map (fun g ↦ c (a * g))
      (hc.measurable.comp (measurable_id.const_mul _)))) →
    ∀ a b : G, c a = c b

end OAI.NumberTheory.Langlands.WireSys
