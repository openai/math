module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.Relay.RelayLatch
public import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.Latch.LatchWire
public import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.Writable
import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.ReadChart
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# The ink is writable
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fabric

open scoped Ac

variable {K C : Ac.{0}} [Tensor K] [Tensor C] [Abel C] [Measured C] [TensorMeasured C]
  {F : TFun K C} {A : Armor} {G : TFun K A.B.N} {X Y Z : K}

namespace Relay

variable (r : Relay F A G)

theorem writable : Writable r.lock.inc r.lock.ink where
  row {X Y} f p h := by
    let q : Sb (F X) := p
    have cl : q.Chart (F.map f) :=
      wireChart F _ _ (h r.lock.exit.spec (fun _ => r.home _))
    have a : r.lock.allows (q.slice (F.map f)) := r.allows fun v => by
      let e := (r.view v).comp r.lock.exit.spec
      have hv := portChart ((A.port v).pull G) ((r.obs v).sb q) f
        (h e (fun _ => r.flat v _))
      exact ⟨_, ((r.obs v).rel_map f).slice cl hv⟩
    exact ⟨r.lock.arrow a, r.lock.faithful cl.section_seq,
      ((q.slice _).push_top.trans cl.range)⟩
  col {X Y} f p h := by
    let q : Sb (F X) := p
    have cl : q.Cochart (F.map f) :=
      wireCochart F _ _ (h r.lock.exit.spec (fun _ => r.home _))
    have a : r.lock.allows (q.coslice (F.map f)) := r.allows fun v => by
      let e := (r.view v).comp r.lock.exit.spec
      have hv := portCochart ((A.port v).pull G) ((r.obs v).sb q) f
        (h e (fun _ => r.flat v _))
      exact ⟨_, ((r.obs v).rel_map f).coslice cl hv⟩
    exact ⟨r.lock.arrow a, r.lock.faithful cl.seq_projection,
      ((q.coslice _).pull_bot.trans cl.ker)⟩

end Relay

end OAI.NumberTheory.Langlands.LatticeModifications.Fabric
