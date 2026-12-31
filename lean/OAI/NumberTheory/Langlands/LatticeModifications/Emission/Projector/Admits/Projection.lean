module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Lot
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Signal

/-!
# Fraction signal between seed inventories

Vertices are passed by repeating grains and copying any yaw.
Relief edges are copied. On horizontal edges the signal permits
using any `Sale`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission
open _root_.CategoryTheory Filter DG PIT
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J : Type}
variable {D : Type} [AddCommGroup D]

namespace Projector.Admits

variable [Serre.Available.{0}]
variable {x : Lot K I} {y : Lot K J} {b : x.U.Branch y.U} {P : Projector x y b}
variable (h : P.Admits) (eff : D → Prop)

@[instance_reducible]
def vert : (x.core.seeds eff).Obj → (y.core.seeds eff).Obj :=
  fun (c,a) => (h.image c,a)

structure PathSet (c d : (x.core.seeds eff).Obj) where
  paths : Type
  den : paths → Option ((y.core.seeds eff).edge (h.vert eff c) (h.vert eff c))
  num : paths → (y.core.seeds eff).edge (h.vert eff c) (h.vert eff d)

@[instance_reducible]
def pathSet {c d} (e : (x.core.seeds eff).edge c d) : PathSet h eff c d :=
  match e with
  | .horizontal (x := c) (y := d) f a =>
    ⟨P.Sale (c := c.val) (d := d.val) f,
     fun p => some (.horizontal (G := y.core.graph) (H := relief eff)
      (x := h.image c) (y := h.image c) p.den a), fun p => .horizontal (G := y.core.graph)
      (H := relief eff) (x := h.image c) (y := h.image d) p.num a⟩
  | .vertical c r => ⟨Unit,fun _ => none, fun _ => .vertical (G := y.core.graph)
      (h.image c) r⟩

@[instance_reducible]
def signal : Signal (x.core.seeds eff) (y.core.seeds eff) where
  v := h.vert eff
  paths e := (pathSet h eff e).paths
  den e := (pathSet h eff e).den
  num e := (pathSet h eff e).num

theorem full : (h.signal eff).Full := by
  intro c d e
  cases e with
  | @horizontal c d f a => exact h.sale c d f
  | vertical => exact ⟨()⟩

end Projector.Admits
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
