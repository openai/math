module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Kite.KiteGear
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.KiteCastle
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.KiteReadyAPI.KiteReady
public import OAI.NumberTheory.Langlands.AG.Wing.Real
import OAI.NumberTheory.Langlands.AG.Wing.Char
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.KiteLayer
import OAI.NumberTheory.Langlands.AG.PerfectionPoint

/-! # From wing data to kite gear -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space QC

open GD AG.Wing

private lemma modelPerf {R : Roster} {X : Space R.k} {d} (h : AG.Wing.Body X d) :
    ∃ d, SmoothModel R.p (X.perfection R.p) d := by
  have := h.qp
  exact ⟨_, (Smooth.smoothModel _ h.smooth h.pure).perfection⟩

namespace Kite

lemma gearAPI (R : Roster)
    [CourtyardAPI R.k] [ChartedAPI R.k] [AmpleAPI] [Grass.API] [ProjB.CellAPI]
    [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
    [FlatCyclesAPI R.k] [ChowModelAPI R.k] [QPFlatAPI R.k]
    [KiteReadyAPI R] [WingAPI R.k R.p] [TorchAPI R.k R.p] :
    GearAPI R := by
  constructor
  intro W T ι l n K h
  obtain ⟨-, z, r, -⟩ := KiteReadyAPI.ready h
  obtain ⟨_, light⟩ := WingAPI.conservation r
  obtain ⟨m, w⟩ := liftArrow (g := K.F.sp) (W.costumeMap l)
    (W.olive_equivariant l T).map (by rw [h.flam, Shape.flam]; simp)
  have a : (air T l).Airy := ((Layer.plain W l).reframe T).fresh.toAiry
  let L := Fire.torch a light.blowup h.surcharge (by rw [h.clip]; rfl)
  obtain ⟨d, approx⟩ := TorchAPI.stage L h.clean (W.table_affine _)
    (W.kite_actor h.level) (W.dance _)
      (carryAir (W.costumeMap l) (W.atlasAct l).fresh.toAiry)
      m h.keeps h.ramp r.foot

  refine ⟨⟨h, L, m, w, d, approx, modelPerf h.clean.body_S, modelPerf h.clean.body_Q,
    light.pqp, r.foot, light.closed_rs, light.closed_rq, light.dense, ?_, ?_⟩⟩
  · obtain ⟨e, v⟩ := K.F.rs_stamp
    rw [← v, Sec.zeroSet_iso, Sec.zeroSet_pull, K.base.cuts_s.range]
    exact h.clean.dense_s.preimage (PerfectEquiv.proj R.p _).isHomeomorph.isOpenMap
  · erw [K.F.rq_b, Sec.zeroSet_pull, K.base.cuts_q.range]
    exact h.clean.dense_q.preimage (PerfectEquiv.proj R.p _).isHomeomorph.isOpenMap

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Kite
