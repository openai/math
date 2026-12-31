module

public import OAI.NumberTheory.Langlands.LatticeModifications.Foundry.FabricAPI.FabricAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Foundry.FuelExists
public import OAI.NumberTheory.Langlands.WireRealization
public import OAI.CategoryTheory.Langlands.ActionRealization.DenseAction
public import OAI.NumberTheory.Langlands.LatticeModifications.ChartKit
import OAI.NumberTheory.Langlands.TransverseWire
import OAI.NumberTheory.Langlands.LatticeModifications.Book.TensorBookValid
import OAI.NumberTheory.Langlands.LatticeModifications.Foundry.Open
import OAI.NumberTheory.Langlands.LatticeModifications.Foundry.Pen.Play
import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.Relay.RelayDisplay
import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.Relay.RelayWritable
import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.WireMeter
import OAI.NumberTheory.Langlands.WireSys.Emb.Factor
import OAI.NumberTheory.Langlands.WireSys.OpBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Socket.SocketPower

/-!
# Fabrication integration
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

open Supply Dust

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {g : Foundry B S} {W : WireSys B.N}

namespace Foundry

open CategoryTheory.Langlands

variable [HasWireRealizations.{0}] [ActionRealization.{0}] [ChartKit] [FurnaceKit]

open Fabric

omit [HasWireRealizations] [ChartKit] [FurnaceKit] in
private theorem meter (A : Armor) (v : A.View) : (A.eye v).toll.Meter := by
  obtain ⟨w,h,_⟩ := (A.socket v).exists_power (A.backlit v)
  exact w.meter h

private theorem achieve (hg : g.Ready) (fuel : g.Reserve) : g.complete := by
  intro W x c m
  have := c.independent
  obtain ⟨C, _, _, _, _, R, e, -, he⟩ := W.op.exists_wire_realization
  let r : Relay R x.a x.wire := {
    view := fun v => (x.special v).comp (e.inv he).spec
    home := fun p => ⟨_, e, _, e.app_inv he p, WireSys.flat_of_independent _⟩
    flat := fun v {_} p => c.flat v (e.inv he p)
    graph := fun p f => c.graph (e.inv he p) f
  }
  let j := r.lock.enter.comp e
  let P : g.Pen W := {
    N := r.lock.cat
    H := r.lock.inc
    T := r.lock.ink
    e := j
    mass := (funext j.mass_eq).symm.trans m
    write := r.writable
    strict := wire_strict _ r.lock.faithful
    ready := hg
    fuel := fuel
    independent := c.independent
  }
  refine P.wins r.display (meter x.a) r.lock.inc_right (spots x) ?_
  intro v X p
  exact heq_of_eq (congrArg (spots x v X) (e.inv_app he p))

theorem builds_shop (g : Foundry B S) (hg : g.Ready) (fuel : g.Reserve)
    (t : UniversalTransverse g.rank) (u : UniversalTransverse g.mass) :
    ∃ s : g.Shop, s.Official :=
  ⟨_, complete.opens (achieve hg fuel) t u⟩

theorem fabricAPI : FabricAPI where
  make B S r hr hu sup hl hk hk' := by
    obtain ⟨g,h,hg,hf⟩ := exists_fuel r hr hu sup hl hk hk' (fun _ _ _ => Book.Strong.tensor)
    obtain ⟨s,hs⟩ := builds_shop g hg hf (h.symm ▸ hk'.strong.universal)
      (by unfold mass; rw [h]; exact hk.strong.universal)
    exact ⟨g,s,h,hg,hs⟩

end Foundry
end OAI.NumberTheory.Langlands.LatticeModifications
