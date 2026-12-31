module
public import OAI.NumberTheory.Langlands.LatticeModifications.Unit
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Prompt.Lines
import OAI.NumberTheory.Langlands.LatticeModifications.Tale.Twin
import OAI.NumberTheory.Langlands.LatticeModifications.Ends
import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Thread.Renderer.Genuine.Peg
import OAI.NumberTheory.Langlands.AcReassociation

/-! # Constraint edges by detection -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Prompt.Cue.Plays
open Tale DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
  [Serre.Available.{0}] {A : Ac.{0}} [Tensor A]
  {F : Folio M D ι} {L : Lab ι} {m : Seal.Mode} {q : F.Prompt L m A}
  {e : ActionA (F.V L m) A} {c : q.Cue e}
  (h : c.Plays)

local notation "X" => F.X L m

include h

private lemma ext {r x a} (y) (i : IsoA (e (X x) a) r) {f g : Mor r (X y)}
    (w : ∀ᶠ p in F.studio.test.high, (q.Γ p).map f = (q.Γ p).map g) :
    f = g := by
  apply (e.unit _).inv_isIso.cancel_right.mp
  apply i.hom_isIso.cancel_left.mp
  apply h.detect
  filter_upwards [w] with p v
  rw [AF.map_seq,AF.map_seq,v, ← AF.map_seq, ← AF.map_seq]

private lemma split (x p hx) : (q.row x p hx).SplitMono := by
  obtain ⟨k,i⟩ := h.liner.split x p hx
  refine ⟨(q.c.tie _).inv ≫ₐ k ≫ₐ (q.ready.snap x p hx).inv, ?_⟩
  erw [row,Mor.seq_assoc,Mor.seq_assoc (q.l.row x p hx),raₐ% IsoA.hom_inv,
    raₐ% i,IsoA.hom_inv]

private lemma peg (x a p hx) :
    Tie (twin (c.mod p) q.c.zip (q.row x p hx) (q.c.via a))
      (q.row (F.plus x a) p hx)
      (c.sit x a).hom (q.c.F.map (q.step x a p hx).hom) :=
  h.seat ..

private lemma through {x y} (f : F.seeds.edge x y) (p hx hy) :
    Tie (q.row x p hx) (q.row y p hy)
      (F.line L m f) (q.say f p hx hy) :=
  h.toValid.line ..

variable [Rollout.Tools]
private lemma last (x p hx) :
    q.c.F.map (q.wire x p hx ◁ₐ q.c.via.unit.hom) ≫ₐ
      q.c.F.map (q.step x _ p hx).hom ≫ₐ q.say (h.op.last x) p hx hx =
      q.c.F.map (tRUnit _).hom := by
  apply h.good.clear.toGenuine.lastStep
  exact .of_forall fun i =>
    Rollout.lastStep M i (F.stamp.batch i) (x.1.1.atom i) (p.val.box i)

private lemma join (x t u p hx) :
    q.c.F.map ((q.step x t p hx).hom ▷ₐ q.c.via u) ≫ₐ
      q.c.F.map (q.step (F.plus x t) u p hx).hom ≫ₐ
      q.say (h.op.join x t u) p hx hx =
      q.c.F.map (tAssoc ..).hom ≫ₐ
      q.c.F.map (_ ◁ₐ (q.c.via.mul t u).hom) ≫ₐ
      q.c.F.map (q.step x _ p hx).hom := by
  apply h.good.clear.toGenuine.joinStep
  exact .of_forall fun i =>
    Rollout.joinStep M i (F.stamp.batch i) (x.1.1.atom i) (t.1 i) (u.1 i) (p.val.box i)

theorem steps (v : ∃ n, F.studio.Valid L n) :
    c.Steps h.op where
  last x := by
    apply ext h _ (IsoA.refl _)
    filter_upwards [v.choose_spec.tail x] with p hx
    refine Tie.test
      (((Tie.id (q.row x p hx)).map (c.mod p) q.c.zip q.c.via.unit.hom).seq
        ((peg h x _ p hx).seq (through h (h.op.last x) p hx hx)))
      (Tie.last (c.mod p) q.c.zip _)
      (split h ..) ?_
    exact last h ..
  join x t u := by
    apply ext h _ (e.assoc ..).symm
    filter_upwards [v.choose_spec.tail x] with p hx
    refine Tie.test
      (((peg h x t p hx).map (c.mod p) q.c.zip (aid (q.c.via u))).seq
        ((peg h (F.plus x t) u p hx).seq (through h (h.op.join x t u) p hx hx)))
      ((Tie.join (c.mod p) q.c.zip _ _ _).seq
        (((Tie.id (q.row x p hx)).map (c.mod p) q.c.zip (q.c.via.mul t u).hom).seq
          (peg h x (t ⊗ₒ u) p hx)))
      (split h ..) ?_
    exact join h ..

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Prompt.Cue.Plays
