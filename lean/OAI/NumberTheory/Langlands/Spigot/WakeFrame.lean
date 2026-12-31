module

public import OAI.NumberTheory.Langlands.Spigot.Wake
public import OAI.NumberTheory.Langlands.ETFun.EFrame
public import OAI.NumberTheory.Langlands.TensorOp

/-! The diagram criterion on either side follows from the germ tensor functor. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Spigot
open Filter
open scoped Ac

variable {B C : Ac.{0}} [Tensor B] [Tensor C]
variable {I : Type} {l : Filter I}

def wake (G : ETFun l B C) : Wake l B C where
  View := G.Frame
  obj := G
  see := G.idFrame
  mul x y := x.mul y
  Link x y := x.Link y
  arrow x y := x.exists_arrow y
  eq h k := h.equal k
  ident x := x.ident
  zero x y := x.zero y
  add h k := h.add k
  seq h k := h.seq k
  tens h k := h.tensor k
  braid x y := x.braid y
  assoc x y z := x.assoc y z

theorem back {G : ETFun l B C} {X Y : B} {X' Y' : I → C}
    {x : G.Frame X X'} {y : G.Frame Y Y'}
    (e : IsoA X Y) (e' : ∀ i, IsoA (X' i) (Y' i))
    (h : x.Link y e.hom (fun i => (e' i).hom)) :
    y.Link x e.inv (fun i => (e' i).inv) := by
  obtain ⟨f, hf⟩ := y.exists_arrow x e.inv
  filter_upwards [hf, (hf.seq h).equal y.ident e.inv_hom] with i he hi
  have : (e' i).inv = f i := by
    apply (e' i).hom_isIso.cancel_right.mp
    rw [(e' i).inv_hom, hi]
  exact this ▸ he

def wakeOp (G : ETFun l B C) : Wake l B.op C.op where
  View X X' := G.Frame X.unop (fun i => (X' i).unop)
  obj X i := (G X.unop i).op
  see X := G.idFrame _
  mul x y := x.mul y
  Link x y f f' := y.Link x f.unop (fun i => (f' i).unop)
  arrow x y f := by
    obtain ⟨g, hg⟩ := y.exists_arrow x f.unop
    exact ⟨fun i => (g i).op, hg⟩
  eq h k e := by
    subst e
    exact h.equal k rfl
  ident x := x.ident
  zero x y := y.zero x
  add h k := h.add k
  seq h k := k.seq h
  tens h k := h.tensor k
  braid x y := back (tBraid ..) (fun _ => tBraid ..) (x.braid y)
  assoc x y z := back (tAssoc ..) (fun _ => tAssoc ..) (x.assoc y z)

end OAI.NumberTheory.Langlands.Spigot
