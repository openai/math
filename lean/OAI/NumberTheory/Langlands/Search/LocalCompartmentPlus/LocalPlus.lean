module

public import OAI.NumberTheory.Langlands.Search.Compartment

/-!
# Local compartment with an extra generic reference
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Search

variable {L S : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice S] [Ranked S] [CutOK S]
  {X Y : Type} [Lattice X] [Ranked X] [BT X] [Lattice Y] [Ranked Y] [BT Y]
  {o : X} {p : Y}

structure LocalCompartmentPlus (Λ : ℝ) (D : Degree L) (E : Degree S) (H : Score L → Score S)
    (n : ℝ) (P : Prism L o) (Q : Prism S p) (T : X → Y)
    : Prop extends LocalCompartment Λ D E H n P Q T where
  joint_hn {x} : IsScalarBound o x →
    ∃ D' E', P.Adjusts D n x D' ∧ Q.Adjusts E n (T x) E' ∧
      ∀ f, Score.Bounded f → H (D' + f.degree).hn = (E' + (H f).degree).hn

end OAI.NumberTheory.Langlands.Search
