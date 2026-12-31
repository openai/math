module

public import OAI.NumberTheory.Langlands.LatticeModifications.PanelSlice
public import OAI.NumberTheory.Langlands.LatticeModifications.PanelCanonical
import OAI.NumberTheory.Langlands.LatticeModifications.PanelAxes
import OAI.NumberTheory.Langlands.AG.Grass.BlockBasis.BlockExtend
import OAI.NumberTheory.Langlands.AG.OpenImm.ChowOpenSlice
import OAI.NumberTheory.Langlands.AG.Grass.Pullback

/-! # Op normalization at a panel slice -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.chain

open Algebra.Langlands
open AG Space

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p]
    [PerfectRing k p] (n : ℕ) (E : Type) [Finite E]
    [ChowBM k] [Biv (Space k)] [ChowModelAPI k] [Grass.API] [Orientation k]
    [GrassChowAPI k] [FlatBasic k]
    [ChainOrientation p k n E] [PanelNormalization p k n E]

lemma panelSliceLaw : PanelSliceLaw p k n E where
  chart {s X Y} _ _ _ _ {f z i} h := by
    have S := Grass.isPullback f (latSpace.red p k n s.factor) s.grRank
    have T := pb.isPullback (src p k [s]) f
    have w : (pb.fst (src p k [s]) f ≫ panel p k s) ≫ Grass.π .. =
        pb.snd .. ≫ f := by rw [Category.assoc,panel_π,T.w]
    let b := S.lift _ _ w
    have wb : b ≫ Grass.π .. = pb.snd .. := S.lift_snd ..
    have wf : b ≫ Grass.pullback .. = _ := S.lift_fst _ _ w
    have U := IsPullback.of_bot (by rw [wb,panel_π]; exact T) wf.symm S
    have flat := (grass_smooth (latSpace.hasRank_red p k n s.factor) s.grRank).flat
    have := panel_zariski p k s
    let M := (QC.pull f).obj (latSpace.red p k n s.factor)
    obtain ⟨ax,ha⟩ := Grass.BlockBasis.extend p (M := M)
      (fun x => lat.axes (g := h.g x s.factor)
        (congrFun (h.base x).symm s.factor)) (by
      intro A B _ _ φ x j
      exact lat.axes_map _ φ (congrFun (h.natural φ x) _) _ _ _)
    refine (ax.open_cell _ s.card_high_grRank).normalize h.pe
      ((panel_pe p k s).base U) ?_ (flat.base S) rfl wb
      ((panel_bequiv p k s).proper.base U) ?_ _
    · apply S.hom_ext
      · rw [Category.assoc,Category.assoc,wf]
        refine PerfectLocal.hom_ext p (fun A _ y => ?_)
        let c := (i.app y).val.1
        symm
        let x := (z.app y).1
        change (panel ..).app c =
          ⟨f.app x, BlockCell.pt (ax.val x) _ _ s.card_high_grRank⟩
        have e : c.src = f.app x :=
          (i.app y).property.trans (congrArg _ (congrArg (fun j => Hom.app j y) h.over.symm))
        rw [ha]
        apply patch _ _ e
        have ht := congrFun (h.target y) s.factor
        rw [s.map_upper] at ht
        exact ht
      · rw [Category.assoc,Category.assoc,wb]
        exact h.over
    · rw [← Op.post_base _ (e := panel_π ..) (panel_bequiv p k s).proper
          flat.rep S U wb,PanelNormalization.panel,flatOp_base flat]

end OAI.NumberTheory.Langlands.LatticeModifications.chain
