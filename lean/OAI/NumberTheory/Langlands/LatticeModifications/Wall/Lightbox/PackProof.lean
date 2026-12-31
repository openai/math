module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox.Columns
public import OAI.NumberTheory.Langlands.LatticeModifications.Inject
public import OAI.NumberTheory.Langlands.AG.Chern
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Print

/-!
# Coverage and order of auxiliary assembly
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox

open Set _root_.CategoryTheory AG Space

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  {S : Shape R} {i : R.I} {a : ℕ}

open Classical Function

variable [Good (pt R.k)] [MarkProper R.p R.k R.n R.E]
  [ChowModelAPI R.k] [ProjChowAPI R.k]

private lemma cycle_formula [Subsingleton R.I] (x : Bundle S i a) :
    cycle x = ∑ e, (Op.capOut (S.trimPower i e.exp) _ S.auxOrient).act
      (prod.isPullback _ _).flip ((x e).eval (ptClass R.k)) := by
  rw [cycle, LinearMap.comp_apply, assemble, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  let h := (prod.isPullback (bounded R.p R.k R.σ (S.profile i).word a) S.auxiliary).flip
  rw [← Op.base_eval _ h]
  exact Op.thenAs_eval (x e) _ rfl ((columns S i).rep.base h) _

variable [FlatAPI R.k] [ChernAPI R.k] [ChowPointAPI R.k]
  [GradeLaw (Space R.k)]
  [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E] [TrimOrientLaws R]

variable (R) in
theorem pack : Packs R where
  proper S _ _ := ((TrimOrientLaws.aux S).base (prod.isPullback _ _).flip).comp bounded.proper
  perfect_projection _ j := perfect j
  bijective S i a _ := by
    rw [show ⇑(cycle (i := i)) = _ from funext (fun x : Bundle S i a => cycle_formula x)]
    have h := (prod.isPullback (bounded R.p R.k R.σ (S.profile i).word a) S.auxiliary).flip
    have := (columns S i).rep h
    exact ((columns S i).bij h).comp (Bijective.piMap (fun _ : Ray S i => (pt_duality R.k).bijective
      (bounded R.p R.k R.σ (S.profile i).word a).toPt))
  order {S i a} _ x j := by
    let w (e : Ray S i) := wordDim (S.profile i).word - (S.dim : ℤ) +
      (∑ u, e.exp u : ℕ)
    have h := (prod.isPullback (bounded R.p R.k R.σ (S.profile i).word a) S.auxiliary).flip
    have := (columns S i).rep h
    rw [cycle_formula, (columns S i).grade_iff h w
      (fun _ => (auxStrong S i).degree.capOut (degPower ..))]
    refine forall_congr' (fun e => ?_)
    dsimp only [w]
    constructor
    · intro he
      convert he.eval (pt_duality _).degree using 2
      omega
    · intro he
      convert (pt_duality _).reflect_degree he using 1
      omega

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox
