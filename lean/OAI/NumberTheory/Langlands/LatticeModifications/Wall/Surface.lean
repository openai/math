module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Coil
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cloak
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallLand
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooke.Bay
public import OAI.NumberTheory.Langlands.AG.DimAPI
public import OAI.NumberTheory.Langlands.AG.Cup.Stage
public import OAI.NumberTheory.Langlands.AG.GD.TilePort
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Harvest

/-! # Mask preparations: geometry of the surface underlying the coupon -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {l : ℕ}

namespace Lug
variable (Z : Lug S l)

structure Surface : Prop where
  chart : Charted Z.space
  proper : PQPProper Z.map

lemma cart : Cup.Cart Z.gdMap :=
  Z.equivariant.cart_of_level rfl

lemma Surface.stage {Z : Lug S l} (z : Z.Surface) :
    Cup.Stage (S.gd l) Z.gd Z.map :=
  ⟨z.chart,z.proper,_,Z.cart⟩

end Lug

lemma Lug.surface_of_proper [Brooke.Bay R] [ChartedAPI R.k] [NeZero l]
    (Z : Lug S l) (h : PQPProper Z.map) : Z.Surface :=
  ⟨(h.rep IsPullback.of_id_fst (Brooke.Bay.raw _ _)).charted,h⟩

variable {T : Trait S} {M : Model (.plain S l) T}

lemma Model.surface [Brooke.Bay R] [ChartedAPI R.k] [NeZero l]
    (hm : M.Valid) : M.lug.Surface := by
  apply Lug.surface_of_proper
  change PQPProper (M.special.map ≫ (Layer.plain S l).spBase)
  exact (hm.proper.base (pb.isPullback _ _)).comp (.of_isIso _)


lemma Model.screen_tiles [Brooke.Bay R] [ChartedAPI R.k] [NeZero l] [LandAPI S]
    [GD.TileAPI R.k] (hm : M.Polarized) (g : (Layer.plain S l).Gilded) :
    M.lug.gd.Tiled ∧ M.lug.gd.TileBase := by
  have c := hm.layer.habit.chart_sp
  have b : (Layer.plain S l).spAct.gd.TileBase :=
    ⟨c,fun s z => ((LandAPI.fresh _).base s z).1.reduced⟩
  have d : Charted M.special.space := (Model.surface hm.toValid).chart
  refine ⟨?_,d,fun s z => ((LandAPI.fresh _).base s z).1.reduced⟩
  obtain ⟨v,hv⟩ := hm.ample
  apply g.tiled.transfer b M.special.gdMap (M.special.equivariant.cart_of_level rfl)
    d (v.line.pull M.gdSp)
  apply GD.TileAmple.of_relAmple _ c d
  exact hv.base (pb.isPullback _ _)


private lemma avoids {k : Type} [Field k] [ChartDimAPI k] {X : Space k}
    (c : Charted X) {d} (hd : DimLE X d) {s : Set X.Pt}
    (cs : IsClosed s) (de : Dense sᶜ)
    {x} (hx : HasDim x d) : x ∉ s := by
  have rd : DenseRange (ptMap (X.red sᶜ).ι) := by
    simpa only [DenseRange,range_red]
  simpa only [range_red,Set.mem_compl_iff] using
    (c.red cs.isOpen_compl.isLocallyClosed).hits_dense c rd hd hx

namespace Drape
variable (D : Drape M)

lemma surface [Brooke.Bay R] [ChartedAPI R.k] [NeZero l] : D.Q.Surface :=
  D.Q.surface_of_proper D.adornQ.proper

variable [ChartDimAPI R.k] (hm : M.lug.Surface) (dq : D.Q.Surface)
include hm dq

lemma q_dim {d} (hd : DimLE M.lug.space d) : DimLE D.Q.space d :=
  dq.chart.dimLE_immersion hm.chart (ChartDimAPI.closed_immersion D.q_closed) hd

end Drape

lemma Cloak.separate [ChartDimAPI R.k] {n} (C : Cloak M n)
    (hm : M.lug.Surface) (dq : C.Q.Surface)
    {d} (hd : DimLE M.lug.space d) {x}
    (hx : HasDim x d) (h : x ∈ C.stamp.supp) : x ∉ C.swap.stamp.supp := by
  obtain ⟨a,rfl⟩ : x ∈ Set.range (ptMap C.q) := by rwa [C.range]
  have qd := C.q_dim hm dq hd
  have t := dq.chart.lift_hasDim hm.chart C.q qd a hx
  have u := avoids dq.chart qd (EStamp.closed_supp _) C.b_strict t
  rw [EStamp.pull_supp] at u
  exact u

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
