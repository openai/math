module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.AxisArc
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Detect

/-!
# Transfer an analytic arc between sides
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Setback

open AlgebraicGeometry.Langlands

open FieldSetup Scope Quake

/-- A pair at each sample with fixed reduction (in the sense
`SameReduction`) on the target side. If the strings on the source
side come from a flat arc, so do those on the target side.
-/
def Route : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {q : l.Quake} {c : ℝ}, q.Toll c →
    ∀ (hne : ∀ s, Neutral l.perm (q.profile s).word) {s t : Bool}
      {A : Type} [NormedCommRing A] [NormedAlgebra (Grain p) A] [IsUltrametricDist A]
        [CompleteSpace A] [Affinoid (Grain p) A] [Nontrivial A]
      (path : (A →ₐ[Grain p] Grain p) → q.Pair) (o : A →ₐ[Grain p] Grain p),
      (∀ x, SameReduction ((path x).string t) ((path o).string t)) →
      (∃ a : (q.scene s (hne s)).FlatArc A,
        ∀ x, a.strings x () = (path x).string s) →
      ∃ a : (q.scene t (hne t)).FlatArc A,
        ∀ x, a.strings x () = (path x).string t

end OAI.NumberTheory.Langlands.LatticeModifications.Setback
