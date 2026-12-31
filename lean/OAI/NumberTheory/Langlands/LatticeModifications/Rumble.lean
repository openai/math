module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sidecar
public import OAI.NumberTheory.Langlands.LatticeModifications.Cart
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Lot
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Plant

/-!
# Spectators on restricted seed inventories
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac
open DG PIT Filter

variable {I J : Type} {K : Ac.{0}} [Tensor K]
  {N : Ac.{0}} [Abel N] [Measured N]

abbrev PIT.Grain.sidecar (c : Grain (fun _ : I => K)) (a : K) :=
  c.wr (fun _ => a)

namespace Emission.Lot
variable (x : Lot K I)

/-- Twinned seeds (before restoring through tensor constraint). -/
abbrev twin (c : Grain (fun _ : I => K)) (a : K) :=
  (x.grain c).wr (fun i => x.wires i a)

variable (h : x.hedge.Open)
include h

theorem passive {a b : Grain x.M.N} (w : a.w = b.w)
    (u : ∀ i, Mor (a.aux i) (b.aux i)) :
    x.hedge.Legal (Shoot.fromWire x.M a b w (fun i => (x.M.bench i).F.map (u i))) :=
  h.fromWire w (.of_forall fun i => (x.M.bench i).s.supports_passive _ (u i))

def tether (c) (a) :
    x.hedge.Arrow (x.twin c a) (x.grain (c.sidecar a)) where
  shoot i := (x.rod i).tether (c.atom i) a
  legal := x.passive h (a := x.twin c a) (b := x.grain (c.sidecar a)) rfl
    (fun i => ((x.wires i).mul (c.aux i) a).hom)

def untether (c : Grain (fun _ : I => K)) (a) :
    x.hedge.Arrow (x.grain (c.sidecar a)) (x.twin c a) where
  shoot i := (x.rod i).untether (c.atom i) a
  legal := x.passive h (a := x.grain (c.sidecar a)) (b := x.twin c a) rfl
    (fun i => ((x.wires i).mul (c.aux i) a).inv)

private theorem coherent : x.hedge.Coherent := by
  unfold Hedge.Coherent
  rw [h]
  exact .of_forall fun _ => Guard.coherent_any

def sideArrow {c d} (f : x.Arrow c d) (a : K) :
    x.Arrow (c.sidecar a) (d.sidecar a) where
  shoot i := (x.rod i).sideEntry (c.atom i) (d.atom i) (f.shoot i) a
  legal := by
    exact (x.untether h c a).legal.seq (x.coherent h)
      ((h.spectate f (fun i => x.wires i a)).legal.seq (x.coherent h)
        (x.tether h d a).legal)

def sidePush (c : Grain (fun _ : I => K)) {a b : K} (u : Mor a b) :
    x.Arrow (c.sidecar a) (c.sidecar b) where
  shoot i := (x.rod i).sidePush (c.atom i) u
  legal := x.passive h (a := x.grain (c.sidecar a)) (b := x.grain (c.sidecar b)) rfl
    (fun i => (x.wires i).map (c.aux i ◁ₐ u))

def oneArrow (c : Grain (fun _ : I => K)) : x.Arrow c c where
  shoot := Shoot.id _ _
  legal := by exact Hedge.legal_id (x.coherent h) _

omit h

structure Mount (k : AF N K) : Prop where
  free : x.hedge.Open
  cost (i a) : (x.M.bench i).rank (x.wires i (k a)) = len N a

namespace Mount
variable {x} {k : AF N K} (M : x.Mount k)
  {D : Type} [AddCommGroup D] (eff : D → Prop)

abbrev cart : Bench.Cart x.M.bench N where
  take i := k.seq (x.wires i).toAF
  weight := M.cost

abbrev carriage : (x.seeds eff).Carriage N :=
  M.free.cart eff M.cart

abbrev swing (c : x.core.V) (a : N) : x.core.V :=
  ⟨c.val.sidecar (k a), c.property.usage, c.property.width, by
    let d := x.hedge.attach (x.includeGraph.obj c) (M.cart.send x.U a)
    obtain ⟨r,h⟩ := d.property.bound
    refine ⟨r,h.mono fun i hi => ?_⟩
    exact le_trans ((x.M.bench i).rank_eq ((x.rod i).buckle (c.val.atom i) (k a))).symm.le hi⟩

end Mount
end Emission.Lot

section
variable {D : Type} [AddCommGroup D] {M : Machine I}

abbrev PIT.Grove.hor (G : Grove M) (p : D → Prop) (c d : G.V)
    (f : G.edge c d) (u : D) : (G.seeds p).edge (c,u) (d,u) :=
  @DG.Graph.BoxEdge.horizontal G.graph (relief p) c d f u

abbrev PIT.Grove.ver (G : Grove M) (p : D → Prop) (c : G.V)
    {u v : D} (h : (relief p).edge u v) :
    (G.seeds p).edge (c,u) (c,v) :=
  DG.Graph.BoxEdge.vertical (G := G.graph) c h

end

namespace Emission
variable {x : Lot K I} {y : Lot K J} {k : AF N K}

def Lot.Mount.rumble (M : x.Mount k)
    {D : Type} [AddCommGroup D] (eff : D → Prop) :
    (x.core.seeds eff).Carriage N where
  sit c a := (M.swing c.1 a, c.2)
  edge e a := match e with
    | @Graph.BoxEdge.horizontal _ _ c d f u =>
      x.core.hor eff (M.swing c a) (M.swing d a)
        (x.sideArrow M.free (c := c.val) (d := d.val) f (k a)) u
    | .vertical c h => x.core.ver eff (M.swing c a) h
  push c a b u := x.core.hor eff (M.swing c.1 a) (M.swing c.1 b)
    (x.sidePush M.free c.1.val (k.map u)) c.2

namespace Projector

variable [Serre.Available.{0}] {b : x.U.Branch y.U} {P : Projector x y b}
  {c d : Grain (fun _ : I => K)}
  (u : x.hedge.Open) (v : y.hedge.Open)

namespace Sale
variable {f : x.Arrow c d}

private theorem pure_shoot (s : P.Sale f) (a : K) :
    y.pure (c := (rep b.base c).sidecar a)
      (fun j => (y.rod j).sidePeg ((rep b.base c).atom j) (s.peg j) a) =
    (y.sideArrow v s.den a).shoot := by
  funext j
  exact ((y.rod j).side_pure _ _ _).symm

/-- Selling the augmented edge. -/
def side (s : P.Sale f) (a : K) :
    P.Sale (x.sideArrow u f a) where
  peg j := (y.rod j).sidePeg ((rep b.base c).atom j) (s.peg j) a
  legal := by
    exact (s.pure_shoot v a).symm ▸ (y.sideArrow v s.den a).legal
  num := y.sideArrow v s.num a
  sail := s.sail.side a

theorem side_den (s : P.Sale f) (a : K) :
    (s.side u v a).den = y.sideArrow v s.den a :=
  Hedge.Arrow.ext (s.pure_shoot v a)

end Sale

variable (P) in
def sell_push (c) {a a' : K} (t : Mor a a') :
    P.Sale (x.sidePush u c t) where
  peg _ := aid _
  legal := (y.oneArrow v (rep b.base (c.sidecar a))).legal
  num := y.sidePush v (rep b.base c) t
  sail := P.scope.sail_push c.atom t

end Projector
end Emission
end OAI.NumberTheory.Langlands.LatticeModifications
