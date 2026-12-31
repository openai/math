module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Prompt.Lines

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.Pipe
public import OAI.NumberTheory.Langlands.LatticeModifications.Plop

/-! # Scalar shoot in live wires -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare

open _root_.CategoryTheory Filter

open Bench Thread
open scoped Ac

noncomputable section

variable {I : Type} {U : UFrame I} {B : I → Bench} {s : Setting U B}
  [Serre.Available.{0}] {w : s.Watts} {a : thread U B}

local notation "R" => rooms U B

variable (w)

lemma pulse (v : Blip B) (a : thread U B) :
    w.active.impulse (s.arr v) a =
      s.arr (x := a) (y := a) (fun i => (B i).A.impulse (v i) (a.1 i)) := by
  unfold Active.impulse
  rw [w.left_arr, ← s.passive, ← s.passive, ← s.seq, ← s.seq]
  rfl

end
open DG PIT
open scoped Ac

noncomputable section

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
  {F : Folio M D ι} {L : Lab ι} {m : Seal.Mode}
  [Serre.Available.{0}]

variable {v : Blip M.bench}

/-- Scalar seed-edge. -/
def clapper (F : Folio M D ι) (h : Hush F.hedge v) (o : F.hedge.Open)
    (x : F.seeds.Obj) : F.seeds.edge x x :=
  .horizontal (h.sound o x.1.1) x.2

variable {s : F.Setting} (w : s.Watts) (l : F.Liner s)

lemma clapper_read [Rollout.Tools] (h : Hush F.hedge v) (o : F.hedge.Open)
    (x : F.seeds.Obj) (p) (hp : F.roll.live x p) :
    l.read hp hp (F.stroke (clapper F h o x) p) =
      w.active.impulse (s.arr v) (l.wire x p hp) := by
  rw [pulse]
  unfold Folio.Liner.read
  exact congrArg s.arr (funext fun i =>
    plop_fire M v x.1.1 i (F.stamp.batch i) (p.val.box i))

section detector

variable {A : Ac.{0}} [Tensor A] {q : F.Prompt L m A}
  {e : ActionA (F.V L m) A} {b : q.Cue e}

set_option backward.isDefEq.respectTransparency.types false in
private lemma row_cancel (hq : q.Valid) (x p h) {z}
    {f g : Mor z (q.Γ p (F.X L m x))}
    (k : f ≫ₐ q.row x p h = g ≫ₐ q.row x p h) : f = g := by
  unfold Folio.Prompt.row at k
  simp only [← Mor.seq_assoc] at k
  obtain ⟨r, hr⟩ := hq.liner.split x p h
  have k := congrArg (fun a => a ≫ₐ r)
    ((q.c.tie _).hom_isIso.cancel_right.mp k)
  apply (q.ready.snap x p h).hom_isIso.cancel_right.mp
  simp only [Mor.seq_assoc] at k
  erw [hr, Mor.seq_aid] at k
  exact k

lemma detect_line (hb : b.Plays) {x}
    (live : ∀ᶠ p in F.studio.test.high, F.roll.live x p)
    (z : F.seeds.edge x x)
    (f : Mor (F.X L m x) (F.X L m x))
    (h : ∀ p hx, (q.Γ p).map f ≫ₐ q.row x p hx =
      q.row x p hx ≫ₐ q.say z p hx hx) :
    f = F.line L m z := by
  let j := e.unit (F.X L m x)
  apply j.inv_isIso.cancel_right.mp
  apply j.hom_isIso.cancel_left.mp
  apply hb.detect
  filter_upwards [live] with p hx
  have i := row_cancel hb.toValid x p hx
    ((h p hx).trans (hb.toValid.line z p hx hx).symm)
  rw [AF.map_seq, AF.map_seq, i, ← AF.map_seq, ← AF.map_seq]

end detector

end

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare
