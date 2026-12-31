module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox.Smaller
public import OAI.NumberTheory.Langlands.AG.ChowConcrete
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox.Light
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.SmallerClosure
import OAI.NumberTheory.Langlands.AG.GD.GlassClosure
import OAI.NumberTheory.Langlands.AG.Concrete.EssentialClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ClosureGeometry
import OAI.NumberTheory.Langlands.AG.Concrete.ClosureExcision
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.ProjB.CellTotal
import OAI.NumberTheory.Langlands.AG.Grass.Closure
import OAI.NumberTheory.Langlands.AG.ClosureWrap
import OAI.NumberTheory.Langlands.AG.Net.StackClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedBaseClosure

/-!
# Smaller support WK lift (closure)
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete

open Set _root_.CategoryTheory AG Space

open Wall Lightbox Subpacket Mint
open scoped AG.Concrete

attribute [local instance]
  GD.glassAPI chartedAPI ProjB.cellAPI wrapAPI Net.stackClosure

theorem lightbox_lantern {R : Roster} [Subsingleton R.I] {S : Shape R} {i : R.I}
    (L : SlotLevel (S.profile i).word) (W : Subbranch (hanging L)) :
    Function.Surjective (EO.charge : _ →ₗ[ℚ] Micro L W) := by
  have := chowField R.k R.p
  obtain ⟨w⟩ := WrapAPI.wrap ((lightbox_smaller L).masked W).branch
  have br := bright L W.act w
  exact lantern L W (lightbox_smaller L) ((lightbox R).2.1 S i L).2.branch.bproper br

/-- There is a smooth presentation by a full subgroupoid meeting every orbit
even Zar-locally on probes. -/
theorem lightbox_projector {R : Roster} [Subsingleton R.I] {S : Shape R} {i : R.I}
    (L : SlotLevel (S.profile i).word) (W : Subbranch (hanging L)) :
    let G := (palette.action W.act Unit).gd
    ∃ (Z : Space R.k) (f : Z ⟶ palette W.proj Unit),
      ZarSurj (pb.fst G.src f ≫ G.tgt) ∧
      SmoothAtlas R.p Z ∧ Charted (G.restrict f).arr ∧ Flat (G.restrict f).src ∧
      Function.Bijective (WK.pullG (G.restrictMap f) (t := palette.cap W.proj Unit) (Subset.refl _)) := by
  have := chowField R.k R.p
  obtain ⟨w⟩ := WrapAPI.wrap ((lightbox_smaller L).masked W).branch
  have br := bright L W.act w
  exact br.projector

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
