module

public import OAI.NumberTheory.Langlands.LatticeModifications.ThreadLaws
public import OAI.NumberTheory.Langlands.LatticeModifications.Weft
public import OAI.NumberTheory.Langlands.LatticeModifications.ClassFormula
public import OAI.NumberTheory.Langlands.AG.GrassExpansion
public import OAI.NumberTheory.Langlands.AG.ChowModel
import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.CarpetExpansion
import OAI.NumberTheory.Langlands.LatticeModifications.Fix.Pivot

/-!
# Mosaic insertion in localization coordinates
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open _root_.CategoryTheory AG Space Mosaic Fix Step
variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  (n : ℕ) (E : Type) [Finite E] [Grass.API]

section
variable {p k n E}
private lemma pts {w : List (Step n E)} (a : Mosaic w)
    {R : CommAlgCat.{0} k} [PerfectRing R p] (L : Lines p n E R)
    (l : a.Levels) (i : Idxs ([] : List (Step n E))) :
    ∃ t : a.tile p k R, (a.thread p k).app t =
        (a.spool (latSpace.red p k n) (input ..)).app
        ((a.carpetSection (splitSlices p k 0) l).app L.pt) ∧
      ((a.lobe p k).pairIn ≫ pair.fst ..).app t = (splitChain L i).pt ∧
      ((a.lobe p k).pairIn ≫ pair.snd ..).app t = (splitChain L (a.idxs l)).pt := by
  refine ⟨(splitFlags L a l).tile, ?_, ?_, ?_⟩
  · rw [a.thread_app _ (splitMap_pt 0 L).symm]
    exact congrArg (Sigma.mk _) (funext fun b => splitFlag_apply ..)
  · change (chain.nil ..).app ((a.tileBase ..).app _) = _
    rw [LFlags.tile_base]
    exact congrArg (fun f : chain p k [] ⟶ chain p k [] =>
      f.app (splitChain L i).pt) chain.src_nil
  · exact congrArg Chain.pt (splitFlags_chain ..)
end

variable [ChowBM k] [Biv (Space k)] [Orientation k] [ChowModelAPI k]
  [GrassChowAPI k] [FlatBasic k] [GrassExpansionAPI k] [ProperCancel (Space k)]
  [ChainOrientation p k n E] [ChainOrientationLaws p k n E] [PairProper p k n E]
  [CorrMatrix p k n E] [MatrixFormula p k n E]
  [TileOrientation p k n E] [TileOrientationLaws p k n E] [ThreadLaws p k n E]

theorem insertionLaws : InsertionLaws p k n E where
  insertion {w} a := by
    classical
    obtain ⟨K,hK,φ,ι,H⟩ := MatrixFormula.exists_formula (p := p) (k := k) (n := n) (E := E)
    let c (l : a.Levels) := (a.euler (fun e i => ι (z ℚ e i)) l)⁻¹
    have key (j) (i) : ι (Corr.loc (a.create p k) j i) =
        ι (total (z ℚ) j) * ∑ l : a.Levels, if a.idxs l = j then c l else 0 := by
      have hp := H.toLocFormula.pivot
        (a.tileOrient_strong p k).degree (a.lobe_proper p k).into (a.lobe p k).pairIn_src
        (a.loom_rug p k).flat.rep (a.thread_perfect p k) (a.thread_base p k)
        (a.spool_square (latSpace.red p k n) (input ..))
        (s := a.carpetSection (splitSlices p k 0)) (e := fun _ => rfl) (c := c)
        (by
          rw [a.thread_post p k,flatOp_base (a.loom_rug p k).flat]
          exact a.carpet_expansion _ (H.weight 0))
        (fun _ => i) a.idxs (fun _ _ L l => pts a L l i) i j
      simp only [true_and] at hp
      exact hp
    refine ⟨a.create_degree p k, fun l i => ?_, ?_⟩
    · apply ι.injective
      rw [key,Fintype.sum_eq_single l,ite_eq_left rfl]
      · rw [map_div₀,div_eq_mul_inv]
        have e : ι (a.euler (z ℚ) l) = a.euler (fun e i => ι (z ℚ e i)) l := by
          simp [Mosaic.euler,FlagShape.Level.euler,apply_ite ι]
        rw [e]
      · exact fun _ h => ite_eq_right fun e => h (a.idxs_injective e)
    · intro j h i
      apply ι.injective
      rw [key,Finset.sum_eq_zero,mul_zero,map_zero]
      exact fun _ _ => ite_eq_right fun e => h ⟨_,e⟩

end OAI.NumberTheory.Langlands.LatticeModifications
