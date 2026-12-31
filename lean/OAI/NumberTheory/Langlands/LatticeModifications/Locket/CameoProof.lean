module

public import OAI.NumberTheory.Langlands.LatticeModifications.Locket.Cameo
public import OAI.NumberTheory.Langlands.AG.GapStamp
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkerSweepLaw.Sweep
public import OAI.NumberTheory.Langlands.LatticeModifications.Corr.TransposeCross
public import OAI.NumberTheory.Langlands.LatticeModifications.CrossGap
public import OAI.NumberTheory.Langlands.LatticeModifications.TrayProof
public import OAI.NumberTheory.Langlands.LatticeModifications.CourierProof
import OAI.NumberTheory.Langlands.AG.ColoringZariski
import OAI.NumberTheory.Langlands.AG.BranchBasic
import OAI.NumberTheory.Langlands.AG.GD.CartAcyclic
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.OpTack
public import OAI.NumberTheory.Langlands.AG.ChowPoint

/-!
# Gap lifting to the cameo
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Locket

open Set _root_.CategoryTheory AG Space Wall.Mint Node

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {σ : E ≃ E}
  (D : Locket p k σ n)

omit [Finite E] in
lemma branch [MarkerAPI p k n E] : Branch D.seat :=
  (D.H.branch_spine ..).base D.rim_pb

variable [ChowBM k] [Biv (Space k)] [TrayAPI p k n E]

lemma acyclic [MarkerAPI p k n E] [WrapAPI k] [JetAcyclic p k n E] :
    D.cameo.gd.Acyclic := by
  have e := (D.m₁.pos.trans_le D.m₁.le).trans_le D.h₁.le
  have : Zariski (pair p k [D.x,D.y] [D.y,D.x]) := by unfold pair; infer_instance
  have : Zariski (gear p k D.pre [D.x,D.y] [D.y,D.x] D.post) := by
    unfold gear; infer_instance
  have : Zariski (uGear p k σ D.pre [D.x,D.y] [D.y,D.x] D.post D.l) := by
    unfold uGear; infer_instance
  have := palette.zariski (WrapAPI.colorable D.branch) Unit
  exact ((JetAcyclic.acyclic (show 0 < D.s by exact_mod_cast e)).action _).action _

section
omit [TrayAPI p k n E]

variable [Crossing p k n E]

private abbrev primary := uGear.fst p k σ D.pre [D.x,D.y] [D.y,D.x] D.post D.l
private abbrev mu : Op D.primary :=
  (Corr.bare p k D.x D.y).base (uGear.core_isPullback ..)

variable [MarkerOrientation p k n E] [JetOrientation p k n E]
  [ChainOrientation p k n E]

private abbrev fromEast (y : D.output) : Op D.seat :=
  (bounded.pd D.t D.l y).base D.rim_pb

private abbrev fromWest (x : D.input) : Op D.seat :=
  (bounded.pd D.t D.l x).base D.spoke_pb

variable [CorrMatrix p k n E] [CorrMatrixLaws p k n E]
  [CrossingLaws p k n E] [ChainOrientationLaws p k n E]
  [PairProper p k n E] [MarkerSweepLaw p k n E]

private lemma sweep (x : D.input) :
    D.fromEast (D.toss x) = (D.mu.cutPush D.rim_pb (D.fromWest x)).base D.rim_pb := by
  unfold fromEast toss
  erw [← Corr.transpose_cross D.pre D.post D.rx D.ry]
  exact congrArg (fun y => Op.base y D.rim_pb)
    (MarkerSweepLaw.sweep D.m₁ D.m₂ (Corr.bare p k D.x D.y) x)

end

variable [Orientation k] [FlatAPI k] [CycleAPI k] [ChowCharge k]
  [GradeLaw (Space k)] [HomogeneousSeeds (Space k)]
  [ChargeAPI k] [WK.StackAPI k] [StampChargeAPI k]
  [TotalChowAPI k] [EulerOnAPI k]
  [Crossing p k n E] [CrossGap p k n E]

omit [TrayAPI p k n E] in
private lemma gap : D.mu.Gap (thread D.hue) := by
  let L : QC.Line (pair p k [D.x,D.y] [D.y,D.x]) :=
    ⟨_,pair.bottle_rank p k D.x D.y D.y.down D.ry⟩
  exact Op.UGap.pull_stamp (uGear.core_isPullback ..) L _
    (CrossGap.gap D.x D.y D.rx D.ry) D.hue rfl

variable [MarkerOrientation p k n E] [JetOrientation p k n E]
  [ChainOrientation p k n E]
variable [MarkerOrientationLaws p k n E] [JetOrientationLaws p k n E]
  [ChainOrientationLaws p k n E] [MarkProper p k n E]
  [CorrMatrix p k n E] [CorrMatrixLaws p k n E]
  [CrossingLaws p k n E] [PairProper p k n E] [MarkerSweepLaw p k n E]
  [MarkerAPI p k n E] [WrapAPI k] [JetAcyclic p k n E]
  [BranchExcisionAPI k] [ChowModelAPI k]

lemma faces_hom {x : D.input} {n} (hx : x.HasDegree n) :
    FacesAll D.stamp (D.west.pull (D.L.petal p k σ x))
      (D.east.pull (D.H.petal p k σ (D.toss x))) := by
  have br₁ := (D.H.branch_spine p k σ).bproper.rep
  have br₂ := (D.L.branch_spine p k σ).bproper.rep
  have d := ((bounded.pd_gradedIso D.m₂).degree x n).mpr hx
  obtain ⟨κ,_,ew⟩ := D.gap br₁ D.rim_pb (AG.locus.pb D.seat D.hue.supp) (a := D.fromWest x)
    (d.base D.spoke_pb)
  have cut : D.fromWest x - D.fromEast (D.toss x) = (thread D.hue).cutPush (AG.locus.pb ..) κ :=
    sub_eq_iff_eq_add'.mpr (by rw [D.sweep]; exact ew)
  obtain ⟨v⟩ := WrapAPI.wrap D.branch
  have west : EO.op (D.west.pull (D.L.petal p k σ x)) = v.focus (D.fromWest x) := by
    rw [op_pull D.west, SlotLevel.op_petal]
    exact palette.Wrap.focus_bank br₂ (D.L.closed_cape ..) D.cameo.closed _
      D.spoke_pb _ v _
  have east : EO.op (D.east.pull (D.H.petal p k σ (D.toss x))) =
      v.focus (D.fromEast (D.toss x)) := by
    rw [op_pull D.east, SlotLevel.op_petal]
    exact palette.Wrap.focus_bank br₁ (D.H.closed_cape ..) D.cameo.closed _
      D.rim_pb _ v _
  apply FacesAll.of_bind D.acyclic
  rw [west, east, ← map_sub, cut]
  exact focus_through v D.branch.bproper.rep D.cameo.closed D.scope.map D.hue κ

variable (p k n E) in
lemma cameoLaw [Good (pt k)] [ChowPointAPI k] : CameoLaw p k n E where
  faces {σ} D x := by
    have : Good (bounded p k σ D.dst D.a) := bounded.proper.rep (.id_horiz _)
    rw [← ofCH_eval_pt x]
    generalize x.eval (ptClass k) = y
    induction y using (GradeLaw.split (bounded p k σ D.dst D.a)).inductionOn with
    | add z w hz hw =>
      obtain ⟨a,ha⟩ := hz
      obtain ⟨b,hb⟩ := hw
      refine ⟨a+b,?_⟩
      simp only [map_add,ha,hb,sub_add_sub_comm]
    | homog i z hz => exact D.faces_hom (ofCH_degree hz)

end OAI.NumberTheory.Langlands.LatticeModifications.Locket
