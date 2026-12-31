module
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.AcBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Stroke

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT
open scoped Ac

open DG Filter Bench
variable {I D : Type} {M : Machine I} [AddCommGroup D]

namespace Folio
variable {ι : Type} (F : Folio M D ι)

namespace Prompt
open Bench.Thread
variable {F} [Serre.Available.{0}] {L : Lab ι} {m : Seal.Mode}
  {A : Ac.{0}} [Tensor A] {q : F.Prompt L m A}

namespace Valid
variable (h : q.Valid)
include h

set_option backward.isDefEq.respectTransparency.types false in
lemma row_stroke {x y} (d : F.seeds.edge x y) (p hx hy) :
    (q.Γ p).map (F.line L m d) ≫ₐ q.row y p hy =
      q.row x p hx ≫ₐ q.c.renderArr (q.l.bound.stroke d p hx hy q.l.mask) := by
  unfold row
  erw [← Mor.seq_assoc, q.ready.edge d _ hx hy,
    Mor.seq_assoc, ← Mor.seq_assoc (q.l.view.map _), h.liner.stroke d _ hx hy]
  erw [Mor.seq_assoc (q.l.row ..)]
  erw [h.good.tie (q.l.bound.stroke d p hx hy q.l.mask)]
  simp only [Mor.seq_assoc]

  rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma row_cancel (x p hx) {Z} {f g : Mor Z (q.Γ p (F.X L m x))}
    (e : f ≫ₐ q.row x p hx = g ≫ₐ q.row x p hx) : f = g := by
  obtain ⟨k, hk⟩ := h.liner.split x p hx
  unfold row at e
  replace e := congrArg
    (· ≫ₐ (q.c.tie _).inv ≫ₐ k ≫ₐ (q.ready.snap x p hx).inv) e
  simp [Mor.seq_assoc] at e
  erw [← Mor.seq_assoc (q.l.row x p hx), hk, Mor.aid_seq, IsoA.hom_inv,
    Mor.seq_aid, Mor.seq_aid] at e
  exact e

lemma step_load [Rollout.Tools] (o : F.hedge.Open)
    (x : F.seeds.Obj) (a d : F.thread) (f : Arr a d)
    (hf : Supported F.hedge.region f) (p) (hx : F.roll.live x p) :
    q.c.active.wl (q.wire x p hx) (q.c.renderArr f) ≫ₐ
        q.c.F.map (q.step x d p hx).hom =
      q.c.F.map (q.step x a p hx).hom ≫ₐ
        q.c.renderArr (q.l.bound.stroke (o.load x a d f hf) p hx hx q.l.mask) :=
  h.good.clear.cross (.of_forall fun i =>
    congrFun (q.l.bound.stroke_load o x a d f hf p hx q.l.mask) i)
end Valid

namespace Cue
variable {e : ActionA (F.V L m) A} (b : q.Cue e)

lemma sees_passive (x) {a d : A} (g : Mor a d) :
    b.Sees x (q.c.F.map g) (e.map (aid _) g) := by
  intro p hx
  rw [q.c.active.wl_passive]
  have u := (b.mod p).natural (aid (F.X L m x)) g
  have v := q.c.zip.natural (aid (q.wire x p hx)) g
  rw [AF.map_aid] at u v
  unfold grow
  apply ((b.mod p).move _ _).hom_isIso.cancel_left.mp
  erw [← Mor.seq_assoc, ← u]
  simp

  erw [← v, ← Mor.seq_assoc, ← q.c.action.map_seq, Mor.aid_seq, Mor.seq_aid,
    ← Mor.seq_assoc (q.c.action.map _ (aid a)), ← q.c.action.map_seq, Mor.seq_aid, Mor.aid_seq]

  rfl

omit [Serre.Available] in
private lemma cube {C : Ac} {X Y X' Y' W Z W' Z' : C}
    {f : Mor X Y} {f' : Mor X' Y'} {g : Mor W Z} {g' : Mor W' Z'}
    {a : Mor X X'} {d : Mor Y Y'} {j : Mor W W'} {k : Mor Z Z'}
    {u : Mor X W} {v : Mor Y Z} {p : Mor X' W'} {r : Mor Y' Z'}
    (front : f ≫ₐ v = u ≫ₐ g)
    (left : a ≫ₐ p = u ≫ₐ j)
    (right : d ≫ₐ r = v ≫ₐ k)
    (back : f' ≫ₐ r = p ≫ₐ g')
    (base : g ≫ₐ k = j ≫ₐ g') :
    (f ≫ₐ d) ≫ₐ r = (a ≫ₐ f') ≫ₐ r := by
  rw [Mor.seq_assoc, right, ← Mor.seq_assoc, front, Mor.seq_assoc, base,
    ← Mor.seq_assoc, ← left, Mor.seq_assoc, ← back, Mor.seq_assoc]

namespace Plays
variable [Rollout.Tools] {b} (h : b.Plays)
include h

lemma sit_load (x : F.seeds.Obj) {a d : F.thread} (f : Arr a d)
    (hf : Supported F.hedge.region f)
    {u} (s : b.Sees x (q.c.renderArr f) u)
    (live : ∀ᶠ p in F.studio.test.high, F.roll.live x p) :
    u ≫ₐ (b.sit x d).hom =
      (b.sit x a).hom ≫ₐ F.line L m (h.op.clear.load x a d f hf) := by
  apply (b.sit x d).inv_isIso.cancel_right.mp
  apply h.detect
  filter_upwards [live] with p hx
  rw [AF.map_seq, AF.map_seq _ (_ ≫ₐ _)]
  refine congrArg (· ≫ₐ _) ?_
  apply h.toValid.row_cancel (F.plus x d) _ hx
  rw [AF.map_seq, AF.map_seq]
  exact cube (s p hx) (h.seat x a p hx) (h.seat x d p hx)
    (h.toValid.row_stroke (h.op.clear.load x a d f hf) p hx hx)
    (h.toValid.step_load h.op.clear x a d f hf p hx)

lemma spot (x : F.seeds.Obj) {a d : F.thread} (g : Mor a d)
    (live : ∀ᶠ p in F.studio.test.high, F.roll.live x p) :
    e.map (aid (F.X L m x)) (q.c.via.map g) ≫ₐ (b.sit x d).hom =
      (b.sit x a).hom ≫ₐ F.line L m (h.op.carriage.push x g) := by
  refine h.sit_load x (Thread.wire g) (.of_forall fun _ => Stored.supports_passive ..) ?_ live
  unfold Bench.Setting.Tinsel.renderArr
  rw [h.good.clear.passive]
  exact b.sees_passive x _

end Plays
end Cue
end Prompt
end Folio
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
