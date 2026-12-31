module

public import OAI.NumberTheory.Langlands.Transverse.Echo.Thick
public import OAI.NumberTheory.Langlands.TensorOp

/-!
# Opposite of an echo
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Transverse.Echo

open scoped Ac


variable {C : Ac.{0}} [Tensor C] {r : C → ℝ}

def op (E : Echo r) : Echo (fun X : C.op => r X.unop) where
  I := E.I
  u := E.u
  proper := E.proper
  countable := E.countable
  Frame X Y := E.Frame (fun n => (X n).unop) (fun i => (Y i).unop)
  diag X := E.diag X.unop
  mul x y := E.mul x y
  Link x y f g := E.thicken.Link y x (fun n => (f n).unop) (fun i => (g i).unop)
  battery X := E.battery (fun n => (X n).unop)
  arrow x y f := E.thicken.arrow y x (fun n => (f n).unop)
  equal h h' := E.thicken.equal h h'
  ident x := E.thicken.ident x
  zero x y := E.thicken.zero y x
  seq h h' := E.thicken.seq h' h
  tensor h h' := E.thicken.tensor h h'
  assoc x y z :=
    E.sat_inv (fun _ => tAssoc ..) (fun _ => tAssoc ..) (E.assoc x y z)
  pair {X Y Z W} f :=
    E.thicken.pair (show Mor (Z.unop ⊗ₒ W.unop) (X.unop ⊗ₒ Y.unop) from f.unop)

end OAI.NumberTheory.Langlands.Transverse.Echo
