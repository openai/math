module

public import OAI.NumberTheory.Langlands.AG.ClosedReduced
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Siren
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Point
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.White
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
public import OAI.NumberTheory.Langlands.Plaques.WeightFD

/-!
# A piece-valued key on loci over the white region
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
open AG Space Plaques _root_.CategoryTheory

variable {R : Roster} {S : Shape R}

/-- For a fundamental domain of the integral subgroup modulo a level
subgroup, one can make a measurement rig that resolves an age-piece
on every white locus, compatible with the badge reading over that
fundamental domain. Used to choose frames on marker loci. -/
def Keyed (A : Ordnance S) :=
  ∃ k : ℕ, ∀ (i : R.I) (q : Eon) (h : q.Valid S 0), k ≤ q.l →
  ∀ U : Set A.D.Stone,
    IsClopen U → Fixed (R.keystone q.t) U →
    Independent ((R.JBox : Set R.JAll) \ R.keystone q.t) U → flood R.JBox U = Set.univ →
    ∃ X : A.Rig, q.l ≤ X.O.level ∧
      ∀ (Y : Space R.k), Reduced Y → DenseRange (fun x : Y R.home => point x ⊥) →
      ∀ f : Y ⟶ X.O.sp,
        (∀ y : Y R.home, ∃ b : Badge S R.home, b.White ∧
          b.low X.O.level = X.O.spBase.app (f.app y)) →
        ∃ g : Y ⟶ h.piece i,
          ∀ (y : Y R.home) (b : Badge S R.home) d, d ∈ U → b.White →
            f.app y = X.r.pick b.inspector d → h.Named i b (g.app y)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
