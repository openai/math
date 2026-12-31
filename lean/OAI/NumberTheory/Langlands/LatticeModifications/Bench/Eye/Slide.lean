module

public import OAI.NumberTheory.Langlands.LatticeModifications.BenchDefs
public import OAI.NumberTheory.Langlands.AF.Scales
public import OAI.NumberTheory.Langlands.Ac.CuffPair.Abelian

/-!
# Eye width variation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye

open scoped Ac

variable {B : Bench} {H K : Heart} (u : B.Eye H) (v : B.Eye K)

/-- Comparison between observations: reduction arrows into the realization
of the narrower view in the wider world. Kept as data with separate
validity predicate, e.g. when working with families valid eventually. -/
structure Slide where
  incl : AF H.C K.C
  down (X : B.N) : Mor (v.eval X) (incl (u.eval X))

namespace Slide

variable {u v} (s : Slide u v)

/-- An integral period pair giving a cuff after evaluation. -/
def Fits {X : B.N} (p d : B.Arr X X) : Prop :=
  Ac.CuffPair (v.map p) (s.down X) (v.map d)

structure Valid (r : ℝ) : Prop where
  scales : s.incl.Scales r
  natural {X Y : B.N} (f : B.Arr X Y) :
    v.map f ≫ₐ s.down Y = s.down X ≫ₐ s.incl.map (u.map f)
  supply (X : B.N) (R) : B.S.Bank R →
    ∃ p d : B.Arr X X, B.s.Supports R p ∧ B.s.Supports R d ∧ s.Fits p d

end Slide

end OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye
