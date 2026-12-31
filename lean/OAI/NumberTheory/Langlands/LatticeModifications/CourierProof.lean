module

public import OAI.NumberTheory.Langlands.LatticeModifications.Courier
public import OAI.NumberTheory.Langlands.AG.AffineEtale
public import OAI.NumberTheory.Langlands.AG.Excision
public import OAI.NumberTheory.Langlands.AG.Focus
import OAI.NumberTheory.Langlands.AG.BranchBasic
import OAI.NumberTheory.Langlands.AG.Separated

/-!
# EO pull along ferry
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Set _root_.CategoryTheory AG Space Wall.Mint

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)]

lemma op_pull [BMLaws (Space k)] [CycleAPI k] {X Y : Node k}
    (u : X.Map Y) (x : Y.E) :
    EO.op (u.pull x) =
      SupOp.enlarge u.sub (SupOp.pull u.f rfl (EO.op x)) := by
  rw [Node.Map.pull, EO.pullLE_apply, EO.op_enlarge _ X.support, EO.op_pull]
  · rfl
  · exact Y.support.preimage u.map

variable [Orientation k] [FlatBasic k] [AffineEtaleAPI k]

lemma rel_flat {X Y Z W : Space k} {p : Z ⟶ X} {q : W ⟶ Y}
    {G : GD X} {H : GD Y} {f : Y ⟶ X}
    {P : G.Action p} {Q : H.Action q} {m : GD.Map H G f}
    {s : P.Span Q m} (hp : Branch p) (hq : Branch q)
    (v : s.Valid) : BFlat s.rel 0 := by
  have : Branch s.rel := by
    apply Branch.of_comp _ (hp.pb_snd f).finiteMap.affine.separated
    rw [s.rel_proj, ← s.hi_proj]
    exact v.closedImm.branch.comp hq
  exact (this.finiteMap.affine.bsmooth_etale v.etale).flat

namespace uBranch.Transfer
variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
  (n : ℕ) (E : Type) [Finite E] [MarkerAPI p k n E]
  [TrayAPI p k n E] [BranchExcisionAPI k] [CycleAPI k] [ChowModelAPI k]
variable [MarkerOrientation p k n E] [JetOrientation p k n E]
  [ChainOrientation p k n E]

lemma courier : Courier p k n E where
  petal := by
    intro σ v w L H b F r c h x
    have lp : Branch (L.spine p k σ) := MarkerAPI.piece_branch L.range
    have hp : Branch (H.spine p k σ) := MarkerAPI.piece_branch H.range
    apply (TrayAPI.bijective σ H).injective
    rw [op_pull (ferry h.valid), map_smul, SlotLevel.op_petal, SlotLevel.op_petal]
    refine ((ferries h.valid).focus lp.bproper.rep hp.bproper.rep
      (L.closed_cape ..) (H.closed_cape ..)
      h.valid (rel_flat lp hp h.valid) _ (H.wrap ..)
      (bounded.pd L.t L.l x)).trans ?_
    rw [h.op, map_smul]

end OAI.NumberTheory.Langlands.LatticeModifications.uBranch.Transfer
