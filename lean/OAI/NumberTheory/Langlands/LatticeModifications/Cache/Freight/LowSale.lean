module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Cube
public import OAI.NumberTheory.Langlands.LatticeModifications.Spool

/-! # Core issuance comparison -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}


open Emission Projector

def swing {a b} (s t) (f : Shoot M a b) :
    Tape M (stack s a.box t) (stack s b.box t) :=
  (f.tape.wl s).wr t

def leg (d : Bool) (p s : Batch M.N) (v : Grain M.N) (t : Batch M.N)
    {a : Grain M.N} (f : Shoot M a (load p v)) :
    Tape M (stack s a.box t) (joint d p (stack s v.box t)) :=
  (swing s t f).seq (cube d p s v t)

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {J : Type}
  {x : Lot K I} {y : Lot K J} {b : x.U.Branch y.U}
  {P : Projector x y b} {u : P.Band}
  {p s t : Batch x.M.N} {p' s' t' : Batch y.M.N}

def stackStrip (S : Strip u s s') (a) (T : Strip u t t') :=
  (S.mul (u.seed a)).mul T

def jointStrip (d : Bool) (W : Strip u p p') (Q : Strip u s s') :
    Strip u (joint d p s) (joint d p' s') :=
  match d with
  | false => W.mul Q
  | true => Q.mul W

/-- Issue all core changes into loads compatibly with lamp packets and the annual comparison.
This is asked of a Lens along layouts with Issues and Closed. -/
def LowSale (W : Strip u p p') (r : Region x.M) (r' : Region y.M) : Prop :=
  ∀ (a v : Grain (fun _ : I => K))
    (f : Shoot x.M (x.grain a) (load p (x.grain v))),
    f.tape.Uses x.U r →
    let a' := y.grain (rep b.base a)
    let v' := y.grain (rep b.base v)
    ∃ (k : Shoot y.M a' a') (g : Shoot y.M a' (load p' v')),
      k.tape.Uses y.U r' ∧ g.tape.Uses y.U r' ∧
      ∀ {s s' t t'} (S : Strip u s s') (T : Strip u t t') (d) (plug : P.Plugged),
        ((stackStrip S a T).place plug).Sail
          ((jointStrip d W (stackStrip S v T)).place plug)
          (x.v.map (leg d p s (x.grain v) t f).mx)
          (y.v.map (swing s' t' k).mx)
          (y.v.map (leg d p' s' v' t' g).mx)

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight
