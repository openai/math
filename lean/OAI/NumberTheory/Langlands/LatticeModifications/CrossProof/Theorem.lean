module

public import OAI.NumberTheory.Langlands.LatticeModifications.CrossProof.Fold
public import OAI.NumberTheory.Langlands.LatticeModifications.CrossLaws
public import OAI.NumberTheory.Langlands.LatticeModifications.ClassFormula
public import OAI.NumberTheory.Langlands.LatticeModifications.Fix.Ratio.Ratios
public import OAI.NumberTheory.Langlands.LatticeModifications.CrossGap
public import OAI.NumberTheory.Langlands.AG.ChowDescent
import OAI.NumberTheory.Langlands.LatticeModifications.CrossProof.Halves
import OAI.NumberTheory.Langlands.LatticeModifications.CrossProof.Different
import OAI.NumberTheory.Langlands.LatticeModifications.CrossProof.Defect
import OAI.NumberTheory.Langlands.LatticeModifications.CrossProof.Locate

/-!
# Conclusion of the crossing construction

We assume the matrix formula and chain orientation laws.
The matrix law determines bare crossings on rank one uniquely,
so any crossing satisfying the matrix law must realize our recipe.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.CrossProof
open AG

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  (n : ℕ) (E : Type) [Finite E]
  [ChowBM k] [Biv (Space k)] [Orientation k] [ChainOrientation p k n E]
  [CorrMatrix p k n E] [MatrixFormula p k n E]

variable [Fix.Ratio.Ledger p k n E]

variable [ChowModelAPI k] [Grass.API] [ProjChowAPI k] [FlatAPI k] [ChernAPI k]
  [ChainOrientationLaws p k n E] [PanelNormalization p k n E] [PairProper p k n E]
  [CycleAPI k] [CarrierAPI k] [EulerAPI k]

theorem exists_crossing : ∃ c : Crossing p k n E, letI := c; CrossingLaws p k n E := by
  let c : Crossing p k n E :=
    ⟨fun x y => if hy : y.rank = 1 then (fold p k x y hy).some.result else 0⟩
  have b {x y : Step n E} (hy : y.rank = 1) :
      Corr.bare p k x y = (fold p k x y hy).some.result := dite_eq_left hy
  refine ⟨c, ⟨fun hx hy => ?_, fun hx hy a b' => ?_⟩⟩
  · rw [b hy]; exact Fold.degree _
  · rw [b hy]; exact Fold.loc _ hx _ _

variable [CorrMatrixLaws p k n E] [Crossing p k n E] [CrossingLaws p k n E]

theorem exhibits {x y : Step n E} (hx : x.rank = 1) (hy : y.rank = 1) :
    ∃ z : Fold p k x y, Corr.bare p k x y = z.result := by
  obtain ⟨z⟩ := fold p k x y hy
  refine ⟨z, CorrMatrixLaws.inj (Corr.bare_degree hx hy) z.degree ?_⟩
  exact Matrix.ext fun b a => (Corr.loc_bare hx hy a b).trans (z.loc hx a b).symm

theorem recipe : ExchangeRecipe p k n E where
  same {x y} hx hy hf := by
    have := awake (p := p) (k := k) hx
    obtain ⟨z, b⟩ := exhibits p k n E hx hy
    rw [b]
    exact z.recipe hx hf
  distinct hx hy hf := by
    obtain ⟨z, b⟩ := exhibits p k n E hx hy
    rw [b]
    exact z.graph hf

theorem crossGap [DescentAPI k] : CrossGap p k n E where
  gap x y hx hy := by
    obtain ⟨z, b⟩ := exhibits p k n E hx hy
    rw [b]
    exact z.gap

end OAI.NumberTheory.Langlands.LatticeModifications.CrossProof
