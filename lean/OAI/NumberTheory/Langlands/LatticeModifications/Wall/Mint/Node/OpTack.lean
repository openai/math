module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.FacesAll.Tack
public import OAI.NumberTheory.Langlands.AG.FocusCut
public import OAI.NumberTheory.Langlands.AG.GD.GDAcyclic
import OAI.NumberTheory.Langlands.AG.GD.CartAcyclic
import OAI.NumberTheory.Langlands.AG.GD.Acyclic.Acyclic
import OAI.NumberTheory.Langlands.AG.EOCut

/-!
# Faces on acyclic palettes
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node

open Set _root_.CategoryTheory AG Space locus

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [ChowCharge k]

abbrev thread {P : Space k} {G : GD P} (e : EStamp G) :=
  EO.op (EO.euler e Set.Subset.rfl)

lemma FacesAll.of_bind [BMLaws (Space k)] [CycleAPI k]
    {Y : Node k} (hy : Y.gd.Acyclic) {x y : Y.E} {e : EStamp Y.gd}
    (h : ∃ γ, SupOp.bind Set.Subset.rfl (thread e) γ = EO.op x - EO.op y) :
    FacesAll e x y := by
  obtain ⟨γ,h⟩ := h
  let Z := Y.onSet e.supp
  have : Zariski Y.space := hy.obj
  have : Zariski Z.space := by
    -- As in AG.ChowBuild.Closed
    change Zariski (locus _)
    apply Zariski.of_mono (incl _)
    intro A x h
    refine ⟨⟨x,?_⟩,rfl⟩
    intro q
    obtain ⟨_,φ,t,rfl,_,y,hy⟩ := h.fpqc.exists_flat q
    rw [← point_map, ← hy]
    exact y.property t
  have hz : Z.gd.Acyclic := hy.of_cart e.support.stable.cart_onSet
  obtain ⟨z,rfl⟩ := (hz.bijective_op Z.stable Z.closed).surjective γ
  refine ⟨z,(hy.bijective_op Y.stable Y.closed).injective ?_⟩
  rw [tack, EO.op_bind Y.support e.support Z.support, map_sub]
  exact h

variable [Orientation k] [FlatBasic k] [CycleAPI k]
  [GradeLaw (Space k)] [HomogeneousSeeds (Space k)]
  [ChargeAPI k] [WK.StackAPI k]

lemma focus_through [ChowModelAPI k]
    {X Z : Space k} {G : GD X} {f : Z ⟶ X}
    (w : palette.Wrap f) (rf : BRep f)
    (hs : IsClosed (palette.cap f Unit))
    {H : GD (palette f Unit)} (P : GD.Map H G (palette.proj f Unit)) (e : EStamp G)
    (β : Op (preMap f e.supp)) :
    ∃ γ, SupOp.bind Set.Subset.rfl (thread (e.pull P)) γ =
      w.focus ((thread e).cutPush (locus.pb f e.supp) β) := by
  have i := (EStamp.pull_supp P e).symm
  have ew := EO.pull_euler e.closed_supp Set.Subset.rfl P i
  unfold thread
  rw [← ew, EO.op_pull]
  exact w.focus_cut rf hs (Carries.of_closed e.closed_supp).proper _
    (e.pull P).closed_supp _ _ β

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node
