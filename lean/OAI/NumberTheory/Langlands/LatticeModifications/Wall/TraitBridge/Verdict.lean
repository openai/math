module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TraitBridge.Convention
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TraitBridge.ConcludeTrait
import OAI.NumberTheory.Langlands.AG.MorphismsRed
import OAI.NumberTheory.Langlands.AG.PerfectionLocal
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LayoutGeo
import OAI.NumberTheory.Langlands.AG.CoreAffine
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.ExtensionClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ChartedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureLand
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.HarvestClosure

/-! DVR algebraization checkpoint. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.TraitBridge

open scoped AG.Concrete Concrete
open _root_.CategoryTheory AG Space

public theorem algebraization : Algebraization := by
  intro R S b hb O o Y y
  have := landAPI S
  have := extensionAPI
  have : IsPerfect R.p R.line := by
    let X : Space R.k :=
      { obj := fun A => A, map := fun f => f.hom, map_id := by intros; rfl, map_comp := by intros; rfl }
    change IsPerfect R.p (X.onCore R.p)
    infer_instance
  refine algebraizes (fun _ hs => closedImm_red hs) ?_ ?_ hb o y
  -- cf. Shape.Rattle.Waltz
  · have h := S.inputsOrd_affine
    have := h.isIso_corePerfection R.p
    exact (Affine.of_isIso (S.inputsOrd.corePerfection R.p)).isAffine (h.perfection R.p)
  · let e : S.inputs ≅ pt R.k ×ₛ S.inputs :=
      { hom := prod.lift (toPt _) (𝟙 _)
        inv := prod.snd
        hom_inv_id := rfl
        inv_hom_id := prod.hom_ext (Subsingleton.elim ..) rfl }
    exact Charted.of_iso e (LandAPI.wind (PerfectQP.pt R.p).charted).1

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.TraitBridge
