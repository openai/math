module

public import OAI.NumberTheory.Langlands.LatticeModifications.PanelNormalization.Panel
public import OAI.NumberTheory.Langlands.LatticeModifications.PanelGeo
public import OAI.NumberTheory.Langlands.AG.Grass
public import OAI.NumberTheory.Langlands.AG.ChowFlat
public import OAI.NumberTheory.Langlands.AG.ChowModel
import OAI.NumberTheory.Langlands.AG.ChowHomotopy
import OAI.NumberTheory.Langlands.AG.Op.RightFactor

/-! # Construction of chain orientation -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.chain
open AG

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} [Finite E]
    [ChowBM k] [Biv (Space k)] [ChowModelAPI k] [Grass.API]
    (s : Step n E)

omit [Biv (Space k)] in
lemma panel_bequiv : BEquiv (panel p k s) :=
  letI := panel_zariski p k s
  (panel_pe p k s).bequiv

variable [Orientation k]

variable (n E) in
@[instance_reducible] def canonical : ChainOrientation p k n E where
  step s := (flatOp (Grass.π ..)).thenAs (panel_bequiv p k s).op (panel_π ..)

variable [GrassChowAPI k] [FlatAPI k]

omit [FlatAPI k] in
lemma canonical_step_proper : BProper (src p k [s]) :=
  (panel_bequiv p k s).proper.comp
    (grass_proper (latSpace.hasRank_red ..).isBundle _)

omit [Finite E] [ChowModelAPI k] [Grass.API] in
lemma panel_base_strong :
    (flatOp (Grass.π (latSpace.red p k n s.factor) s.grRank)).Strong (-s.dim : ℤ) := by
  rw [← s.dim_gr]
  exact (grass_smooth (latSpace.hasRank_red ..) _).strong

variable (n E) in
lemma canonical_normalized : letI := canonical p k n E; PanelNormalization p k n E := by
  let := canonical p k n E
  constructor
  intro s
  exact Op.thenEquiv_post (panel_base_strong p k s).rep (panel_bequiv p k s)
    (flatOp _) (panel_π ..)

variable [ChainOrientation p k n E] [PanelNormalization p k n E]

lemma step_eq :
    ChainOrientation.step s =
      (flatOp (Grass.π ..)).thenAs (panel_bequiv p k s).op (panel_π ..) := by
  rw [← PanelNormalization.panel]
  exact (Op.post_thenEquiv (panel_base_strong ..).rep ..).symm

variable (n E) in
lemma chainLaws : ChainOrientationLaws p k n E where
  proper s := canonical_step_proper p k s
  strong s := by
    rw [step_eq]
    have := panel_zariski p k s
    have h := (panel_base_strong p k s).thenAs (panel_pe p k s).homotopy.toStrong
      (panel_π ..)
    simpa only [add_zero] using h

end OAI.NumberTheory.Langlands.LatticeModifications.chain

