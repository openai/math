module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Cue
import OAI.NumberTheory.Langlands.AcReassociation

/-! # Line delivery in the ambient setting -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Prompt
open scoped Ac
open _root_.CategoryTheory

set_option backward.isDefEq.lazyProjDelta false

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
  {F : Folio M D ι} {L : Lab ι} {m : Seal.Mode}
  [Serre.Available.{0}] {A : Ac.{0}} [Tensor A]
  {q : F.Prompt L m A}

section
variable (q)

def say {x y} (e : F.seeds.edge x y) (p hx hy) :
    Mor (q.c.F (q.wire x p hx)) (q.c.F (q.wire y p hy)) :=
  q.c.renderArr (fun i => (F.stroke e p).fire i (q.l.mask i))

def sound (x) {p p' : F.Token} (u : p ⟶ p') (hp hp') :
    Mor (q.c.F (q.wire x p hp)) (q.c.F (q.wire x p' hp')) :=
  q.c.renderArr (fun i => (F.ray x u).fire i (q.l.mask i))

end

namespace Valid

variable (v : q.Valid)
include v

set_option backward.isDefEq.respectTransparency.types false in
lemma line {x y} (e : F.seeds.edge x y) (p hx hy) :
    (q.Γ p).map (F.line L m e) ≫ₐ q.row y p hy = q.row x p hx ≫ₐ q.say e p hx hy := by
  erw [row, row, raₐ% q.ready.edge e p hx hy, raₐ% v.liner.stroke e p hx hy]
  unfold Liner.read
  erw [v.good.tie]
  rw [Mor.seq_assoc, Mor.seq_assoc]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma beam (x) {p p' : F.Token} (u : p ⟶ p') (hp hp') :
    (q.gauge.beam u).app (F.X L m x) ≫ₐ q.row x p' hp' =
      q.row x p hp ≫ₐ q.sound x u hp hp' := by
  erw [row, row, raₐ% q.ready.beam x u hp hp', raₐ% v.liner.ray x u hp hp']
  unfold Liner.read
  erw [v.good.tie]
  rw [Mor.seq_assoc, Mor.seq_assoc]
  rfl

variable [Rollout.Tools]

lemma say_edge {x y} (e : F.seeds.edge x y) (a p hx hy) :
    q.c.active.wr (q.say e p hx hy) (q.c.via a) ≫ₐ q.c.F.map (q.step y a p hy).hom =
      q.c.F.map (q.step x a p hx).hom ≫ₐ q.say (v.op.carriage.edge e a) p hx hy := by
  apply v.good.clear.toGenuine.swap
  refine .of_forall fun i => ?_
  cases e with
  | horizontal e d =>
    exact Rollout.swap_edge M i (F.stamp.batch i) (a.1 i) (e.shoot.val i) (p.val.box i)
  | vertical x _ =>
    exact Rollout.swap_id M i (F.stamp.batch i) (a.1 i) (x.1.atom i) (p.val.box i)

lemma say_push (x) {a b} (g : Mor a b) (p hx) :
    q.c.active.wl (q.wire x p hx) (q.c.F.map (q.c.via.map g)) ≫ₐ
      q.c.F.map (q.step x b p hx).hom =
    q.c.F.map (q.step x a p hx).hom ≫ₐ q.say (v.op.carriage.push x g) p hx hx := by
  erw [← v.good.clear.passive]
  apply v.good.clear.toGenuine.cross
  exact .of_forall fun i =>
    Rollout.step_add M i (F.stamp.batch i) (x.1.1.atom i) (p.val.box i) (Bench.Thread.wire g i)

end Valid
end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Prompt
