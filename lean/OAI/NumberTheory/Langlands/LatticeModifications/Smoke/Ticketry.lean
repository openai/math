module
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Prompt.Pilot
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Prompt.Cue.Plays.Shanty

/-! Ride through Cue.sit. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Smoke

open PIT Filter Bench Bench.Thread
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
  {F : Folio M D ι} [Serre.Available.{0}] {L : Lab ι} {m : Seal.Mode}
  {A : Ac.{0}} [Tensor A] {q : F.Prompt L m A}
  {s : ActionA (F.V L m) A} {c : q.Cue s}

/-- Sit-specific version of Ride. Also for an actor arrow measuring a
supported load. -/
structure Ticket (t : c.Plays) : Prop where
  edge {x y} (f : F.seeds.edge x y) (a) :
    s.map (F.line L m f) (aid (q.c.via a)) ≫ₐ (c.sit y a).hom =
      (c.sit x a).hom ≫ₐ F.line L m (t.op.carriage.edge f a)
  push (x : F.seeds.Obj) {a d : F.thread} (g : Mor a d) :
    s.map (aid (F.X L m x)) (q.c.via.map g) ≫ₐ (c.sit x d).hom =
      (c.sit x a).hom ≫ₐ F.line L m (t.op.carriage.push x g)
  load (x : F.seeds.Obj) {a d : F.thread} (f : Arr a d)
      (h : Supported F.hedge.region f) {u} (sees : c.Sees x (q.c.renderArr f) u) :
    u ≫ₐ (c.sit x d).hom =
      (c.sit x a).hom ≫ₐ F.line L m (t.op.clear.load x a d f h)

lemma ticket [Rollout.Tools] {b} (t : c.Plays) (h : F.studio.Valid L b) :
    Ticket t where
  edge := (t.waltz h.tail).spin
  push x _ _ g := t.spot x g (h.tail x)
  load x _ _ f hf _ sees := t.sit_load x f hf sees (h.tail x)

end OAI.NumberTheory.Langlands.LatticeModifications.Smoke
