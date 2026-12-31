module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stock
public import OAI.NumberTheory.Langlands.LatticeModifications.Install
public import OAI.NumberTheory.Langlands.LatticeModifications.Physical
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Rote
public import OAI.NumberTheory.Langlands.LatticeModifications.Origin

/-! # Assembling the deployments -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open ArithmeticIntersections Arith
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]

namespace Warehouse
variable (W : Warehouse S)

structure Socket (p : Nat.Primes) (e : (W.B.prime p).Eval) where
  a : Place.Podium W.bg
  v : Vocal (W.f.rep.seq a.cast.core) (W.fiber p e)
  road : a.A.S.Routes
  knob : a.R.door.Knob a.emb W.M0
  bright : a.R.Bright
  landed : W.Landed p e a.cast v
  fit : W.Fit a road knob
  stored : a.Stored
  rote {d : ℝ} (hd : 0 < d) : (a.A.R.port hd).active.Rote a.emb
  origin : letI := W.center p; W.Origin p e a v knob

theorem deploy [VelocityKit.{0}]
    (ready : ∀ p, letI := W.center p; W.f.Ready p)
    (h : ∀ p e, Nonempty (W.Socket p e)) :
    ∃ V : Palace S, V.toWarehouse = W ∧ V.Physical ∧ V.Installed ∧
      V.Stocked ∧ V.Practiced ∧ V.Homeward := by
  let s p e := (h p e).some
  let V : Palace S := {
    W with
    venue p e := (s p e).a
    vocal p e := (s p e).v
    highway p e := (s p e).road
    knobAll p e := (s p e).knob
    brightAll p e := (s p e).bright
  }
  exact ⟨V, rfl, ⟨ready, fun p e => (s p e).landed⟩,
    ⟨fun p e => (s p e).fit⟩, ⟨fun p e => (s p e).stored⟩,
    ⟨fun p e => (s p e).rote⟩, fun p e => ⟨(s p e).origin⟩⟩

end Warehouse
end OAI.NumberTheory.Langlands.LatticeModifications
