module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Lot.Footage.Thread
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector.Admits.Projection

/-!
# A signal on cores clipped for sampling
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector

open _root_.CategoryTheory DG PIT Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J : Type}
variable {D : Type} [AddCommGroup D] {e : D → Prop}
variable {x : Lot K I} {y : Lot K J}
variable {L : Type} {W : UFrame L} {A B : L → Type} {π : ∀ i, A i → I} {ρ : ∀ i, B i → J}
variable {u : Lot.Footage x W π} {v : Lot.Footage y W ρ}
variable [Serre.Available.{0}] {b : x.U.Branch y.U} {P : Projector x y b}

structure Threadcast (ad : P.Admits) (u : Lot.Footage x W π) (v : Lot.Footage y W ρ) : Prop where
  stretches (a : u.Thread) : v.clips.Eligible (y.grain (ad.image a.seed).val) a.width

namespace Threadcast

variable {ad : P.Admits} (h : Threadcast ad u v) (eff : D → Prop)

@[instance_reducible]
def image (a : u.part.V) : v.part.V :=
  ⟨ad.image a.seed,a.width,h.stretches a⟩

@[instance_reducible]
def vert : (u.part.seeds eff).Obj → (v.part.seeds eff).Obj :=
  fun (c,a) => (h.image c,a)

structure PathSet (c d : (u.part.seeds eff).Obj) where
  paths : Type
  den : paths → Option ((v.part.seeds eff).edge (h.vert eff c) (h.vert eff c))
  num : paths → (v.part.seeds eff).edge (h.vert eff c) (h.vert eff d)

@[instance_reducible]
def pathSet {c d} (e : (u.part.seeds eff).edge c d) : PathSet h eff c d :=
  match e with
  | .horizontal (x := c) (y := d) f a =>
    ⟨P.Sale (c := c.seed.val) (d := d.seed.val) f,
     fun p => some (.horizontal (G := v.part.graph) (H := relief eff)
      (x := h.image c) (y := h.image c) p.den a), fun p => .horizontal (G := v.part.graph)
      (H := relief eff) (x := h.image c) (y := h.image d) p.num a⟩
  | .vertical c r => ⟨Unit,fun _ => none, fun _ => .vertical (G := v.part.graph)
      (h.image c) r⟩

@[instance_reducible]
def signal : Signal (u.part.seeds eff) (v.part.seeds eff) where
  v := h.vert eff
  paths e := (pathSet h eff e).paths
  den e := (pathSet h eff e).den
  num e := (pathSet h eff e).num

theorem full : (h.signal eff).Full := by
  intro c d e
  cases e with
  | @horizontal c d f a => exact ad.sale c.seed d.seed f
  | vertical => exact ⟨()⟩

variable {C : Type*} [Category* C]

def restrict {X : (x.core.seeds e).Rep C} {Y : (y.core.seeds e).Rep C}
    (c : (ad.signal e).Carry X Y) :
    (h.signal e).Carry (X.pre (u.toCore e)) (Y.pre (v.toCore e)) where
  iso i := c.iso _
  isIso f := by
    have := c.isIso ((u.toCore e).map f)
    cases f <;> exact this
  commute f := by
    have := c.commute ((u.toCore e).map f)
    cases f <;> exact this

end Threadcast
end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector
