module

public import OAI.NumberTheory.Langlands.DG.Graph.Coach
public import OAI.NumberTheory.Langlands.LatticeModifications.Cart
public import OAI.NumberTheory.Langlands.LatticeModifications.DapClip

/-!
# Clipped Carriage
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Clippings

open DG Graph _root_.CategoryTheory

variable {I J D : Type} {U : UFrame I} {M : Machine J} {S : I → Type}
  {p : ∀ i, S i → J} (c : Clippings U M p)
  {N : Ac.{0}} [Abel N] [Measured N]

abbrev rowCart (k : Bench.Cart M.bench N) (i : I) :
    Bench.Cart (M.retake (p i)).bench N :=
  ⟨fun _ => k.take _,fun _ => k.weight _⟩

variable (k : Bench.Cart M.bench N)

abbrev clipped (x : c.Clip) (a : N) : c.Clip where
  grain := x.grain.wr (fun i => k.take i a)
  width := x.width
  grown := (c.flat.attach (c.erase.obj x) (k.send _ a)).property
  eligible := x.eligible.mono fun i h =>
    ((c.row i).attach ⟨_,h⟩ ((rowCart (p:=p) k i).send _ a)).property

variable [AddCommGroup D] (eff : D → Prop) (o : c.flat.Open)

def coach : (c.grove.seeds eff).Carriage N where
  sit x a := (c.clipped k x.1 a,x.2)
  edge
    | @BoxEdge.horizontal _ _ x y e d, a =>
      @BoxEdge.horizontal c.grove.graph _ (c.clipped k x a) (c.clipped k y a)
        (o.spectate e (fun i => k.take i a)) d
    | .vertical x e, a => BoxEdge.vertical (G:=c.grove.graph) (c.clipped k x a) e
  push x a b f :=
    let g i := (M.bench i).A.wl (x.1.grain.aux i) ((M.bench i).F.map ((k.take i).map f))
    @BoxEdge.horizontal c.grove.graph _ (c.clipped k x.1 a) (c.clipped k x.1 b)
      ⟨Shoot.fromWire M _ _ rfl g,o.fromWire _ (.of_forall fun i =>
        ((M.bench i).s.supports_passive _ _).wl _)⟩ x.2

variable {c k eff o}

lemma base [Tensor N] {C : DGCat.{0}} [Stable C] {X : (c.flat.grove.seeds eff).Rep C.Obj}
    {s : ActionA C.triCat.ac N} (h : (o.cart eff k).Rides X.trace s) :
    (c.coach k eff o).Rides (X.pre (c.forget eff)).trace s := by
  obtain ⟨i,n,v⟩ := h
  refine ⟨fun x => i ((c.forget eff).obj x),fun e a => ?_,fun x => v ((c.forget eff).obj x)⟩
  have t := n ((c.forget eff).map e) a
  cases e <;> exact t

variable (k o) {i : I}

private lemma folded_ok {x} (h : ((c.lift eff i).saloon N).ok x) :
    (c.lift eff i).ok ((c.coach k eff o).fold.obj x) :=
  ((c.row i).attach ⟨_,h⟩ ((rowCart (p:=p) k i).send _ x.2)).property

private lemma folded_has (u : (c.row i).Open) {x y e}
    (h : ((c.lift eff i).saloon N).has (v:=x) (w:=y) e) :
    (c.lift eff i).has ((c.coach k eff o).fold.map e) := by
  cases e with
  | horizontal e a =>
    cases e with
    | horizontal e d => exact (u.spectate ⟨_,h⟩ (fun j => k.take (p i j) a)).legal
    | vertical => trivial
  | @vertical x a b e =>
    let g j := (M.bench (p i j)).A.wl (x.1.grain.aux (p i j))
      ((M.bench (p i j)).F.map ((k.take (p i j)).map e))
    exact u.fromWire (x:= (c.clipped k x.1 a).grain.retake (p i) (x.1.width i))
      (y:= (c.clipped k x.1 b).grain.retake (p i) (x.1.width i)) (f:=g) rfl (.of_forall fun j =>
      ((M.bench (p i j)).s.supports_passive _ _).wl _)

lemma fold_gloss {C : DGCat.{0}} [Stable C] (u : (c.row i).Open)
    (Y : ((c.row i).grove.seeds eff).Rep C.Obj) :
    Nonempty (((c.lift eff i).saloon N).Gloss
      (((c.lift eff i).fill Y).pre (c.coach k eff o).fold)
      (Y.pre (u.cart eff (rowCart k i)).fold)) := by
  refine ⟨⟨fun x h => (c.lift eff i).iso Y _ (folded_ok k o h), ?_⟩⟩
  intro x y e h a b
  have t := (c.lift eff i).nat Y _ (folded_has k o u h) (folded_ok k o a) (folded_ok k o b)
  cases e with
  | horizontal e _ => cases e <;> exact t
  | vertical => exact t

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Clippings
