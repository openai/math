module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Cruise
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.DockOrient
public import OAI.NumberTheory.Langlands.AG.StrongDimension

/-!
Cruise activation via Strong Dimension.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape
variable {R : Roster} (S : Shape R) {m l : ℕ∞} {A : R.Alg}

attribute [local instance] Tidy.perfect

variable [ChowBM R.k] [Biv (Space R.k)]
    [MarkerOrientation R.p R.k R.n R.E] [Good (pt R.k)]
    [S.Tidy] [DockOrientLaws R]
    [CycleAPI R.k] [OpDetectAPI R.k] [ChowPointAPI R.k]
    [ChowModelAPI R.k]

lemma cruiseLaw : S.CruiseLaw where
  cruise r hx := by
    rename_i a t m x
    have : PerfectLocal R.p (pt R.k) :=
      inferInstanceAs (PerfectLocal R.p ((pt R.k).onCore R.p))
    have : PerfectLocal R.p (S.ship t m x) := by unfold ship; infer_instance
    have d := S.strong_passOrient r hx
    have := d.rep.source
    refine ⟨perfectQP_via_model R.p _, ?_⟩
    simpa using d.dimLE

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
