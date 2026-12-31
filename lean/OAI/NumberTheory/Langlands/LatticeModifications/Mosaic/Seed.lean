module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Moss
public import OAI.NumberTheory.Langlands.LatticeModifications.Inject
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkCH.Action

/-!
# Creation correspondence on explicit seed flag fiber
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mosaic

open _root_.CategoryTheory AG AG.Space _root_.OAI.NumberTheory.Langlands.Witt

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {w : List (Step n E)} (σ : Equiv.Perm E) (a : Mosaic w)

def mossPath : a.moss p k ⟶ chain p k w :=
  a.mossTile p k ≫ a.tileChain p k

lemma mossPath_src : a.mossPath p k ≫ chain.src .. = toPt _ ≫ latSpace.stdHom .. := by
  rw [mossPath,Category.assoc,tileChain_src]
  exact (a.moss_pb ..).w

lemma mossPath_tgt : a.mossPath p k ≫ chain.tgt .. = toPt _ ≫ latSpace.stdHom .. := by
  rw [mossPath,Category.assoc,tileChain_tgt]
  exact (a.moss_pb ..).w

variable {p k a} {A : CommAlgCat.{0} k}

private lemma mossSrc (x : a.moss p k A) :
    ((a.mossPath p k).app x).src = latSpace.std p n E A :=
  congrArg (·.app x) (a.mossPath_src p k)

private lemma mossTgt (x : a.moss p k A) :
    ((a.mossPath p k).app x).tgt = latSpace.std p n E A :=
  congrArg (·.app x) (a.mossPath_tgt p k)

variable (p k a)

def mossMarked : a.moss p k ⟶ marked p k σ w :=
  (markedSub ..).lift (a.mossPath p k) (fun _ => by
    constructor
    · rw [mossSrc,mossTgt,latSpace.F_std]
    · rw [mossTgt])

def mossFlag : a.moss p k ⟶ bounded p k σ w 0 :=
  (marked.piece ..).lift (a.mossMarked p k σ) (fun x => by
    rw [marked.piece_mem]
    change Within 0 ((a.mossPath p k).app x).tgt (latSpace.std p n E _)
    rw [mossTgt])

variable [ChowBM k] [Biv (Space k)]
    [TileOrientation p k n E]

/-- Flag cycle in the radius-zero piece. -/
def seed : Op (bounded p k σ w 0).toPt :=
  (a.mossOrient p k).post (a.mossFlag p k σ) rfl

variable [TileOrientationLaws p k n E]

lemma seed_degree : (a.seed p k σ).HasDegree (-a.dim : ℤ) :=
  ((a.tileOrient_strong ..).degree.base _).post _

lemma seed_proper : BProper (a.moss p k).toPt :=
  (a.tileBase_proper ..).base (a.moss_pb ..)

variable {p k σ} [Finite E]
    [ChainOrientation p k n E] [ChainOrientationLaws p k n E]
    [PairProper p k n E] [ProperCancel (Space k)]
    [MarkActionLaws p k n E] [MarkProper p k n E] [Good (pt k)]
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : J p k n σ →* Module.End ℂ W)

-- Composite definitional equalities
set_option backward.isDefEq.lazyProjDelta false

/-- The formal creator class used in salary determination has literal geometric
representative the oriented flags at the standard lattice, in the radius-zero
piece. The coefficient vector is inserted unchanged. -/
theorem act_seed (v : W) :
    MarkCH.act ρ (a.create p k) (MarkCH.std _ v) =
      MarkCH.inject ρ (a.seed p k σ) v := by
  let L := a.lobe p k
  let f := a.tileBase p k ≫ chain.nil ..
  have e : f ≫ chain.src .. = a.tileBase p k := by simp [f]
  have hf : BProper f :=
    BProper.of_comp (g := chain.src ..) (by rw [e]; exact a.tileBase_proper ..) (.iso _)
  let β : Op f := (chain.orient ..).divide e (a.tileOrient p k)
  have comp : (chain.orient ..).thenAs β e = a.tileOrient p k :=
    (chain.orient_strong ..).then_divide hf.rep e _
  have create : a.create p k = β.post L.pairIn L.pairIn_fst := by
    apply Corr.rel_injective
    erw [Mosaic.create,Lobe.rel_create,Corr.rel,Op.thenAsₗ_apply]
    erw [Op.thenAs_post _ β (.iso _)
      (a.lobe_proper ..).into (pair.fst_proper ..).rep _ _ e L.pairIn_src,comp]
    rfl
  let u := marked.std p k n σ ≫ marked.forget ..
  have s : IsPullback u (𝟙 _) (chain.src ..) (latSpace.stdHom ..) := .of_vert_isIso ⟨rfl⟩
  have t : IsPullback (a.mossTile p k) (toPt _) f u := by
    refine .of_bot ?_ ?_ s
    · rw [Category.comp_id,e]; exact a.moss_pb ..
    · change _ = _ ≫ latSpace.stdHom .. ≫ chain.nil ..
      rw [← Category.assoc,(a.moss_pb ..).w,Category.assoc]
  have one : (chain.orient ..).act s (ptClass k) = ptClass k := by
    rw [chain.orient_nil]
    exact (push_id _).symm.trans ((BEquiv.iso _).push_op ..)
  have cl : (a.mossOrient p k).eval (ptClass k) = β.act t (ptClass k) := by
    rw [mossOrient,Op.base_eval,← comp,Op.thenAs_act _ _ (.iso _) hf.rep s t
      (Category.comp_id _) _ _,one]
  erw [create,MarkCH.std,MarkCH.point,
    MarkCH.act_post _ hf _ _ _ _ _ t (g := a.mossMarked p k σ) rfl,
    seed,MarkCH.inject_post _ _ (a.seed_proper ..),cl]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
