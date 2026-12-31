module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model
public import OAI.NumberTheory.Langlands.AG.ChartedDefs
public import OAI.NumberTheory.Langlands.AG.IsoAbove

/-!
# Valid stages

The broadest geometric hypotheses used for special-fibre calculations.
Projectivity and normality conditions are deliberately separate.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space _root_.CategoryTheory

variable {R : Roster} {S : Shape R}

noncomputable def Ground.origin (G : Ground) : pt _ ⟶ G.line where
  app _ := (0 : G.Coord _)
  naturality f _ := (map_zero (core.map _ f).hom).symm

/-- Away from the special point. -/
def Ground.generic (G : Ground) : Set G.line.Pt :=
  (Set.range (ptMap G.origin))ᶜ

/-- Locally étale over the total atlas and unchanged outside the special fibre. -/
structure Layer.Valid (O : Layer S) : Prop where
  charted : Charted O.space
  etale ⦃U : Space R.k⦄ ⦃u : U ⟶ O.space⦄ :
    PQPChart u → Etale (u ≫ O.forget)
  iso : IsoAbove O.forget (ptMap (prod.fst ..) ⁻¹' R.generic)

def Layer.generic (O : Layer S) : Set O.space.Pt := ptMap O.t ⁻¹' R.generic

variable {O : Layer S} {T : Trait S}

structure Special.Valid (Y : Special O) : Prop where
  layer : O.Valid
  charted : Charted Y.space
  proper : PQPProper Y.map

def Model.generic (M : Model O T) : Set M.space.Pt :=
  ptMap M.map ⁻¹' O.generic

structure Model.Valid (M : Model O T) : Prop where
  layer : O.Valid
  charted : Charted M.space
  proper : PQPProper M.map
  iso : IsoAbove M.map O.generic
  dense : Dense M.generic

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
