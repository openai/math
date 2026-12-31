module

public import OAI.NumberTheory.Langlands.RawPP.Desc
public import OAI.NumberTheory.Langlands.PP.Prod

/-!
# Category of graphs
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

universe u

variable {C : Ac.{u}}

open scoped Ac
open RawPP

namespace RawPP.Box

variable {S : PP C} {X Y : C}

@[instance_reducible] def prod (A : S.Box X) (B : S.Box Y) : S.Box (bip X Y) :=
  ⟨_,_,S.prod_mono A.le B.le⟩

namespace Respects

theorem fst {A : S.Box X} {B : S.Box Y} : (A.prod B).Respects A bip.fst :=
  ⟨inf_le_left, inf_le_left⟩

theorem snd {A : S.Box X} {B : S.Box Y} : (A.prod B).Respects B bip.snd :=
  ⟨inf_le_right, inf_le_right⟩

theorem inl {A : S.Box X} {B : S.Box Y} : A.Respects (A.prod B) bip.inl :=
  ⟨(S.pre_inl_prod ..).ge, (S.pre_inl_prod ..).ge⟩

theorem inr {A : S.Box X} {B : S.Box Y} : B.Respects (A.prod B) bip.inr :=
  ⟨(S.pre_inr_prod ..).ge, (S.pre_inr_prod ..).ge⟩

end Respects
end RawPP.Box

namespace PP

/-- Objects for the graph category. Wires appear as their own tag
to arrange strictness later. -/
inductive Node (S : PP C) : Type u
  | wire (X : C)
  | interval {X : C} (A : S.Box X)

namespace Node

variable {S : PP C}

@[instance_reducible] def base : S.Node → C
  | .wire X => X
  | @interval _ _ X _ => X

@[instance_reducible] def box : (U : S.Node) → S.Box U.base
  | .wire X => S.whole X
  | .interval A => A

end Node

open RawPP.Box.Respects

/-- Category of predicates-as-graphs between boxes. -/
def cat (S : PP C) : Ac where
  Carrier := S.Node
  Hom U V := S.Graph U.box V.box
  group _ _ := inferInstance
  id U := Graph.id U.box
  seq := Graph.seq
  id_seq := Graph.id_seq
  seq_id := Graph.seq_id
  seq_assoc := Graph.seq_assoc
  add_seq := Graph.add_seq
  seq_add := Graph.seq_add
  zero := .wire 0
  id_zero := Graph.Lift.id.eq Graph.Lift.zero (Mor.aid_zero _)
  plus U V := .interval (U.box.prod V.box)
  fst := fst.graph
  snd := snd.graph
  inl := inl.graph
  inr := inr.graph
  inl_fst _ _ := (inl.lift.seq fst.lift).eq Graph.Lift.id (bip.inl_fst ..)
  inl_snd _ _ := (inl.lift.seq snd.lift).eq Graph.Lift.zero (bip.inl_snd ..)
  inr_fst _ _ := (inr.lift.seq fst.lift).eq Graph.Lift.zero (bip.inr_fst ..)
  inr_snd _ _ := (inr.lift.seq snd.lift).eq Graph.Lift.id (bip.inr_snd ..)
  total _ _ := ((fst.lift.seq inl.lift).add (snd.lift.seq inr.lift)).eq Graph.Lift.id
    (bip.total ..)

variable (S : PP C)

/-- Wire inclusion. -/
def wire : AF C S.cat where
  obj := Node.wire
  map f := (Box.Respects.whole f).graph
  map_aid _ := (Box.Respects.whole _).lift.eq Graph.Lift.id rfl
  map_seq _ _ := (Box.Respects.whole _).lift.eq
    ((Box.Respects.whole _).lift.seq (Box.Respects.whole _).lift) rfl
  map_add _ _ := (Box.Respects.whole _).lift.eq
    ((Box.Respects.whole _).lift.add (Box.Respects.whole _).lift) rfl

/-- Read an arrow as a graph. -/
@[instance_reducible] def asGraph {U V : S.cat} (f : Mor U V) :
    S.Graph (Node.box U) (Node.box V) := f

end PP
end OAI.NumberTheory.Langlands
