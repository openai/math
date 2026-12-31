module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Kite.KiteDay
public import OAI.NumberTheory.Langlands.AG.Wing.Fire.Link
public import OAI.NumberTheory.Langlands.AG.BlowupAPI
import OAI.NumberTheory.Langlands.AG.Wing.Flash

/-! # Proving the joint pledge -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Kite.Cargo
open _root_.CategoryTheory AG Space AG.Wing

variable {R : Roster} {S : Shape R} {l : ℕ} {T : Trait S}
  {ι : Type} {K : Kite S ι l} {n : ℕ+} (U : K.Cargo T n)

lemma stamp_ideal : U.e.stamp.ideal = K.F.stamp.ideal :=
  U.ideal.trans K.F.ideal_stamp.symm

lemma regular [StampAPI] : U.e.stamp.Regular := by
  refine QIdeal.Stamp.regular _ U.blowup.domain.blowTest ?_
  rw [U.stamp_ideal,K.F.ideal_stamp]
  exact U.blowup.dense

lemma rs_ideal :
    U.e.ideal.pull (U.rs ≫ U.M.spIncl) = (K.F.stamp.pull K.F.rs).ideal := by
  change U.e.stamp.ideal.pull _ = _
  have j : U.e.stamp.ideal.pull K.F.rs = K.F.stamp.ideal.pull K.F.rs :=
    congrArg (QIdeal.pull · K.F.rs) U.stamp_ideal
  rw [U.rs_sp,QIdeal.Stamp.ideal_pull]
  exact j

lemma strict_dense : Dense (U.e.ideal.pull (U.rs ≫ U.M.spIncl)).good := by
  have h := U.cloak.strict
  rw [EStamp.supp,compl_compl] at h
  rw [EStamp.pull_ideal,EStamp.pull_ideal] at h
  exact h

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [ChernAPI R.k] [StampAPI]

lemma axis : U.cloak.ray = c1 (K.F.stamp.L.pull K.F.rq) := by
  have i : c1 K.F.stamp.L = c1 U.e.stamp.L := c1_iso (U.regular.iso U.stamp_ideal.symm)
  change c1 (U.e.stamp.L.pull (U.rq ≫ U.M.spIncl)) = _
  erw [U.rq_sp,c1_pull,c1_pull]
  exact congrArg _ i.symm

variable [FlatCyclesAPI R.k] [ChowModelAPI R.k] [FlatAPI R.k]
  [EulerAPI R.k] [CarrierAPI R.k] [EulerOnAPI R.k]
  [WingAPI R.k R.p] [ChartedAPI R.k]

lemma pledge (h : K.Good T n) (e : K.F.Foot) : Pledge U := by
  have f := WingAPI.fresh R.p h.clean
  have b := WingAPI.bright (p := R.p) h.clean
  have := f.bubble.qp
  have := f.joint.qp
  have := f.strict.qp
  constructor
  · intro r _
    rw [U.axis]
    exact K.F.spokes b (perf_prop R.p f.proper_dq) _
  · intro r _ w hw
    have hr : w.Regular :=
      w.regular (f.strict.qp.perfection R.p).charted.blowTest (hw.symm ▸ U.strict_dense)
    rw [U.axis]
    exact K.F.strict_euler b e r w hr (hw.trans U.rs_ideal).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Kite.Cargo
