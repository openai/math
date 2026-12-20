module

public import OAI.NumberTheory.ShaFiniteness.Initial.Hall
public import OAI.NumberTheory.ShaFiniteness.Flags.Meter
public import OAI.NumberTheory.EllipticRank.Desk.Concert
public import OAI.NumberTheory.RankCircuits.NSA.StdPart
public import Mathlib.Order.CompleteSublattice

/-!
# Initial meter bridge interface

A choice of parameters for the Ray Certificate plus a small multiplexing
index with actions of every Gate. If a target lattice realizes arrays of cut
letters (`Leaves` below), we obtain a meter.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq XTR
open OAI.NumberTheory.HeckeWeil.AR

set_option synthInstance.maxSize 4096

structure Pod where
  p : Concert
  hall : OAI.NumberTheory.ShaFiniteness.Init.Hall

universe u

namespace Pod

variable (d : Pod)

abbrev Index := d.hall.I

def gate : Gate →* (HPerm d.Index) where
  toFun g := d.hall.move ★(g)
  map_one' := d.hall.move_one
  map_mul' := d.hall.move_mul

abbrev Letter : NSA.Obj.{0} := Temp d.p.I ×ᵢ (Lane d.p.I lanes ×ᵢ fixed ℝ)

abbrev Input : NSA.Obj.{0} := d.Index ⟶ᵢ d.Letter

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

abbrev sub (c : d.p.Book V) (a : d.Letter) : V.Sub :=
  (c.flag (ifst a) (ifst (isnd a))).cut (isnd (isnd a))

@[legal] theorem legal_sub (c : d.p.Book V) : Legal (d.sub c) := by
  unfold sub; legal



/-- Realization of XTR certificate leaf letters and their two-way cut laws.
`cheap` can package auxiliary invariances. -/
structure Leaves (c : d.p.Book V) (L : Type*) [RankLat L] where
  dim_pos : 0 < V.dim
  action : GateAction L
  cheap : CompleteSublattice L
  leaf : d.Input → L
  mem : ∀ a, leaf a ∈ cheap
  length (a b) : len (leaf a ⊓ leaf b) = total L *
    sts ((ravg fun i => (d.sub c (a i) ⊓ d.sub c (b i)).dim) / V.dim)
  equivariant (g : Gate) (a b : d.Input) : (∀ i, b (d.gate g i) = a i) →
    action g (leaf a) = leaf b

def Works : Prop := ∀
  {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj} {c : d.p.Book V}
  {X : Type u} [Flags X] (s : d.Leaves c (OAI.NumberTheory.HeckeWeil.AR.Obj X)),
    ∃ m : Meter X, m.action = s.action ∧ ∀ z t, cut (m.eval z) t ∈ s.cheap

end Pod

class PodTheory : Prop where
  exists_works : ∃ d : Pod, d.Works.{u}

end OAI.NumberTheory.ShaFiniteness
