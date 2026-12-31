module
public import OAI.NumberTheory.Langlands.LatticeModifications.Windrow.Morocco
public import OAI.NumberTheory.Langlands.LatticeModifications.Look
import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Valid.StudioFactor
import OAI.NumberTheory.Langlands.LatticeModifications.Windrow.Band

/-! # Native readiness -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Windrow
open DG _root_.CategoryTheory PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {A : Ac.{0}} [Tensor A]
    {I D ι : Type} [AddCommGroup D] {M : Machine I}
    {F : Folio M D ι} {L : Lab ι} {m : Seal.Mode}
    [Serre.Available.{0}]
    {q : F.Prompt L m A}


namespace Roller
variable {T : Test ι} {i : Link q T} {r : Roller i}
    (u : r.Raw)
include u

lemma list (xs : List F.seeds.Obj) : ∀ᶠ p in T.high, ∀ x ∈ xs, r.live x p := by
  induction xs with
  | nil => simp
  | cons x _ h =>
    exact (h.and (u.high x)).mono fun p w y e =>
      (List.mem_cons.mp e).elim (fun h => h.symm ▸ w.2) (w.1 y)

lemma detects [RoofLaw] (rsl : T.Resolves) (all : ∀ p, r.Shared p) : r.Detects :=
  fun xs {x y} _ _ h => tested rsl (((u.high x).and (u.high y)).and (list u xs))
    (fun _ w => u.ok _ _ w.1.1) (fun _ w => u.ok _ _ w.1.2) (fun p w => h p (all p) w.2)

end Roller

variable {s : ActionA (F.V L m) A} {k : q.Cue s} (p : Paper k)

lemma Paper.ready [CanvasLaw] [Rollout.Tools]
    (b : F.bill.Setup) {a} (v : F.studio.Valid L a) : p.native.Ready := by
  have r := p.raw b
  refine ⟨v.rich.resolves, ?_,r, Roller.detects r v.rich.resolves p.shared⟩
  have t := q.ready.tails
  have h : q.gauge.ink.Good 1 := t.toGood.withView p.plays.liner.scale
  refine ⟨_, ?_, (v.look m h).shows, fun _ f _ hz => v.post_factor t.metal hz f⟩
  intro z hz
  have w := (v.priced h).complete (v.inside hz)
  exact ⟨fun _ => w.direct,fun _ => w.inverse⟩

lemma readout {e : Performance (F.venue L m).C A} {c : q.Cue e.action}
    {p : Paper c} {z : Track q} (a : Pass z p.native e c) :
    ∃ θ : Follows (z.line F.studio.test) (gander q).rep e.action,
      Attested _ _ e θ ∧
      ∀ x n, F.roll.live x n → ∀ w,
        (z.observing (gander q) θ n).move (F.X L m x) w =
          (c.mod n).move (F.X L m x) w := by
  obtain ⟨θ,r,f⟩ := a
  refine ⟨θ,r,fun x n h w => ?_⟩
  have b := (f x n h).align n (.id (q.Γ n)) w h
  erw [q.c.action.map_aid,Mor.aid_seq,Mor.seq_aid] at b
  exact IsoA.ext b

end OAI.NumberTheory.Langlands.LatticeModifications.Windrow
