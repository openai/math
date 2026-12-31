module

public import OAI.NumberTheory.Langlands.MarkerBasic
public import OAI.NumberTheory.Langlands.Port.PortObserve
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Neutral.ArrayNeutral
import OAI.NumberTheory.Langlands.Actuate
import OAI.NumberTheory.Langlands.BlochKato.MarkerLanding.Play
import OAI.NumberTheory.Langlands.BlochKato.Raw

/-!
# Marker bridges exist
-/

namespace OAI.NumberTheory.Langlands

open Mark ArithmeticIntersections Packet
open scoped Ac

variable {R : Arith}

namespace ArithmeticIntersections.Arith.Bundle

variable {X Y : R.Bundle}

private theorem height_pre_bot (h : X.Neutral) (k : Y.Neutral) (f : Mor X.inB Y.inB) :
    X.height (R.gen.pp.pre f ⊥) = 0 := by
  apply h.height_eq_zero_iff.mpr
  refine le_antisymm (h.nonpos _) ?_
  let g := R.obj.map f
  change 0 ≤ X.d ((X.map Y g).pull ⊥)
  rw [Mor.pull_bot, ← X.fiber_ker]
  refine le_trans ?_ (X.deg_le_d_fiber _)
  rw [(h.obj.deg_ker_range k.obj g).1, EReal.coe_zero]

private theorem height_gateGraph (h : X.Neutral) (f : IsoA X.inB X.inB) (a : Mat) :
    (X.array (Langlands.bip a a)).height (X.gateGraph f a) = 0 :=
  height_pre_bot (h.array _) (h.array a)
    (X.arrays.map bip.fst ≫ₐ Mat.lift X.arrays X.arrays f.hom a - X.arrays.map bip.snd)

end ArithmeticIntersections.Arith.Bundle

namespace BlochKato

variable {W : Wires R} {r : Regs finiteKit.groupoid R} {M : Mega W} [Port.Observe]

private theorem gauge [R.Ambient] (m : MarkerGate r M) {g} (h : M.Realizes g)
    {A : Lab finiteKit} (p : Place A) (x : (r.bundle A).Cut) :
    g (m.putCut p x) = (r.bundle A).height x := by
  obtain ⟨X,e,he⟩ := Word.Placement.exists_cover _ p.finite
  have hx : (W.obj X).Neutral :=
    W.eval_induction (P := fun B => B.Neutral)
      Arith.NeutralTensor.unit W.neutral Arith.NeutralTensor.tensor _
  rw [← m.putCut_raw p e he, h.gauge_putCut, Port.height_cut _ (r.neutral_bundle A) hx (W.pos_obj X),
    m.valid.rank_obj, r.rank_bundle, div_one, ENNReal.ofReal_one, one_mul]

/-- Existence of marker bridges. -/
public theorem haveMarker : HaveMarker := by
  constructor
  intro R W r b M q
  obtain ⟨l,hl⟩ := b.rawMarker.exists_landing q.toValid
  obtain ⟨m,rfl⟩ := l.exists_gate
  have h : MarkerGate.AllLocated := fun c =>
    let ⟨A,p,f,hf⟩ := c.exists_gateLab
    ⟨A,p,f,hf.symm⟩
  refine ⟨{
    toMarkerGate := m
    actuator := m.actuate h
    rep_act := fun c => m.rep_actuate_act h c
    gate_rename := b.gate_rename m hl
    gauge_putCut := gauge m
    flat := ?_
  }⟩
  intro g hg c a
  rw [← hg.rep, m.rep_actuate_graph]
  exact M.hub.height_gateGraph q.neutral _ _

end BlochKato
end OAI.NumberTheory.Langlands
