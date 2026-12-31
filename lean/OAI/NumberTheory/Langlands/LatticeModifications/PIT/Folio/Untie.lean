module
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Stroke
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Prompt.Pilot

/-! Release of a unit wire: the actor's canonical trivialization matches the static unitor. -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT
open scoped Ac

open DG Filter Bench
variable {I D : Type} {M : Machine I} [AddCommGroup D]

namespace Folio
variable {ι : Type} {F : Folio M D ι}
open Bench.Thread
variable [Rollout.Tools]


@[expose] def Open.release (o : F.Open) (x : F.seeds.Obj) :
    F.seeds.edge (F.plus x (tUnit _)) x :=
  o.clear.static F.eff (F.plus x (tUnit _)).1 x.1 rfl (fun i => (M.bench i).F.map (tRUnit (x.1.1.aux i)).hom)
    (.of_forall fun _ => Stored.supports_passive ..) _

lemma Bound.stroke_release (b : F.Bound) (o : F.Open) (x : F.seeds.Obj) (p)
    (hx : F.roll.live x p) (j : ∀ i, M.Mask i) :
    thenDo (Thread.wire (b.rollout x (tUnit _) p hx).hom)
        (b.stroke (o.release x) p hx hx j) =
      Thread.wire (tRUnit (Folio.wire b x p hx)).hom := by
  funext i
  have h := Rollout.step_out M i (F.stamp.batch i) (x.1.1.atom i) (p.val.box i) (aid _)
  rw [Active.wl_aid, Active.wl_aid, Mor.aid_seq, Mor.aid_seq] at h
  exact h.symm

namespace Prompt
variable [Serre.Available.{0}] {L : Lab ι} {m : Seal.Mode}
  {A : Ac.{0}} [Tensor A] {q : F.Prompt L m A}

lemma Valid.step_release (h : q.Valid) (x : F.seeds.Obj) (p) (hx : F.roll.live x p) :
    q.c.active.wl (q.wire x p hx) (q.c.F.map q.c.via.unit.hom) ≫ₐ
        q.c.F.map (q.step x (tUnit _) p hx).hom ≫ₐ
        q.c.renderArr (q.l.bound.stroke (h.op.release x) p hx hx q.l.mask) =
      q.c.F.map (tRUnit _).hom := by
  have g := h.good.clear.toGenuine
  unfold step Bench.Setting.Tinsel.renderArr
  rw [g.pass_hom, Mor.seq_assoc, ← g.seq, q.l.bound.stroke_release,
    ← g.pass_hom]
  exact Renderer.Genuine.unit ..

end Prompt
end Folio
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
end
end

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Prompt.Cue
open scoped Ac
open DG Filter Bench Thread

variable {I D ι : Type} [AddCommGroup D] {M : Machine I} {F : Folio M D ι}
variable {L : Lab ι} {m : Seal.Mode} [Serre.Available.{0}]
  {A : Ac.{0}} [Tensor A] {q : F.Prompt L m A} {e : ActionA (F.V L m) A} {b : q.Cue e}


lemma grow_unit (b : q.Cue e) (x : F.seeds.Obj) (p hx) :
    b.grow x p hx (tUnit _) ≫ₐ q.c.F.map (tRUnit _).hom =
      (q.Γ p).map (e.unit _).hom ≫ₐ q.row x p hx := by
  unfold grow
  apply ((b.mod p).move _ _).hom_isIso.cancel_left.mp
  rw [← Mor.seq_assoc _ _ (q.row ..), (b.mod p).unit]
  rw [← Mor.seq_assoc, ← Mor.seq_assoc, IsoA.hom_inv, Mor.aid_seq, Mor.seq_assoc]
  rw [q.c.zip.zip_unit, q.c.action.unit_nat]

namespace Plays
variable [Rollout.Tools] (h : b.Plays)

set_option backward.isDefEq.respectTransparency.types false in
lemma sit_unit (x : F.seeds.Obj)
    (live : ∀ᶠ p in F.studio.test.high, F.roll.live x p) :
    e.map (aid (F.X L m x)) q.c.via.unit.hom ≫ₐ
        (b.sit x (tUnit _)).hom ≫ₐ F.line L m (h.op.release x) =
      (e.unit _).hom := by
  apply (e.unit _).inv_isIso.cancel_right.mp
  apply h.detect
  filter_upwards [live] with p hx
  rw [AF.map_seq, AF.map_seq _ (e.unit _).hom]
  refine congrArg (· ≫ₐ _) ?_
  apply h.toValid.row_cancel x p hx
  rw [AF.map_seq, AF.map_seq, Mor.seq_assoc, Mor.seq_assoc,
    h.toValid.row_stroke (h.op.release x) p hx hx,
    raₐ% h.seat, raₐ% b.sees_passive x q.c.via.unit.hom p hx,
    h.toValid.step_release, b.grow_unit]

end Plays
end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Prompt.Cue
end
end
