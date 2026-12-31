module

public import OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait.Scene.Camera
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.ArborAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.SignLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.PortLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fresh
public import OAI.NumberTheory.Langlands.AG.GD.TileAPI
public import OAI.NumberTheory.Langlands.AG.AmpleAPI

import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Volume
import OAI.NumberTheory.Langlands.AG.Affine
import OAI.NumberTheory.Langlands.AG.Diagonal

/-! Dominating through the sign, from level-one prices. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait

open AG Space _root_.CategoryTheory

open Wall Shape Filter

variable {R : Roster} {S : Shape R} {D : Setting R} {O : Layer S}
  {Y : Special O}

variable [ChartedAPI R.k] [GD.TileAPI R.k] [CourtyardAPI R.k]
    [S.SignLaw] [S.PortLaw] [AmpleAPI]

lemma dawn (arbor : ArborLaw) (p : Scene Y D) : p.Day := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 (arbor S)
  obtain ⟨q,h,_,_,big⟩ := ((Eon.high_valid S p.a).and (Eon.high_large n)).exists
  have hl : (1 : ℕ∞) ≤ q.l := by exact_mod_cast NeZero.one_le (n := q.l)
  refine ⟨q,h,hl,S.widthPrice S.principal,?_⟩
  have x := (S.atlas_pqp q.l).charted
  have b : (S.gd (q.l : ℕ∞)).TileBase :=
    ⟨x, fun sq hy ↦ ((S.atlasAct q.l).fresh.base sq hy).1.reduced⟩
  have y := (SignLaw.pqp h).charted
  refine (hn q.l big).tiled.positive_of_one b _ (p.outfit h).cart y
    (GD.TileAmple.of_relAmple ?_ x y _) ((hn q.l big).positive hl S.valid_principal)
  refine (PortLaw.lease h.safe (S.withinCores_incl _) ?_
    h.fits).finiteMap.affine.quasiAffine.relAmple_one
  rw [show (S.withinCores_incl p.a).lift = 𝟙 _ from rfl]
  exact ⟨.of_isIso _, .of_isIso _⟩

end OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait
