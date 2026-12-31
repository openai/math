module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Debit
public import OAI.NumberTheory.Langlands.AR.LooseLadderAPI
import OAI.NumberTheory.Langlands.Win.RawFlow.Parcel

/-!
# Boarding a loose ladder

On passing to the loose ladder, our row goes to the whole
segment with windows definitionally unchanged. Not so for
the passive extension; but it's naturally isomorphic.
So we can carry over a cell, mail and debit.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

open scoped Ac

variable {Ω Ξ I : Type} {n : I → ℝ} {Z : AR.Ladder n (Ω × Ξ)} {L : Panel.Law (Ω × Ξ)}
    (h : Z.Good L) (p : AR.Policy) {i : ℕ} (x : (Z.R i).C) (v : I)

local notation "Y" => AR.Ladder.Good.loose h p
local notation "P" => AR.Ladder.step Z i
local notation "P'" => AR.Ladder.step Y i
local notation "y" => AR.Ladder.Good.whole h p i x

/-- Gate: iso from new passive extension to old. -/
def board : Mor (XP P' v y) (XP P v x) :=
  (((Y).R _).win v).map (h.looseIso p i x).hom

theorem sync_board :
    Win.Sync (((Y).clock _).clock v ((P').row y)) ((Z.clock _).clock v ((P).row x))
      (board h p x v) :=
  sync ((Y).clock _) v (h.looseIso p i x).hom

theorem board_iso (a b) : ((board h p x v).seg a b).IsIso :=
  ((P).winIso v x a b).hom_isIso

theorem board_spoke (g a b) :
    spoke P' v y g a b ≫ₐ (board h p x v).seg a b =
      (board h p x v).seg a b ≫ₐ spoke P v x g a b :=
  ((P).op g).winIso_sq ..

theorem board_left (w) (u : Win.Raw ((Z.R i).win v x) w) :
    ((board h p x v).seg 0 w).push (leftRaw P' v y u) = leftRaw P v x u :=
  congrArg _ (Mor.aid_push (((P).loc v).sub u))

section
variable {C : Ac} [Abel C] {U V : C}
    {f : Mor U V} {a : Mor U U} {b : Mor V V} (hf : f.IsIso)
    (sq : a ≫ₐ f = f ≫ₐ b)
include hf sq

private lemma pull_push_iso (v) : f.pull (b.push v) = a.push (f.pull v) := by
  rw [← hf.monic.pull_push (a.push _), ← Mor.seq_push, sq, Mor.seq_push, hf.epic.push_pull]

private lemma pull_range_iso : f.pull b.range = a.range := by
  rw [← b.push_top, pull_push_iso hf sq, f.pull_top, a.push_top]

end

variable {x v} {T : GradeSys.{0}} {M : Signals Ω T}
    (C : Cell (Z.step i) (Z.clock _) v x M)

theorem board_free (w : PosReal) :
    C.page.Free (w := w) ((board h p x v).seg 0 w).range := by
  intro u
  rw [(board_iso h p x v 0 w).epic.range, top_inf_eq, C.page.length, Sb.rk_top]
  rfl

def Cell.aboard [Win.RoomAPI] : Cell P' ((Y).clock _) v y M where
  page := C.page.pull ((Z.R _).win_law v _).toExact (((Y).R _).win_law v _)
    (board h p x v) (sync_board h p x v)
    (fun a b => (board_iso h p x v a b).monic) (board_free h p C)
  mixed u w := by
    apply C.page.pull_free
    change C.page.Free (w := w) (((board h p x v).seg 0 w).push
      (leftRaw P' v y ((Z.R _).sp v u 0 w)))
    rw [board_left]
    exact C.mixed u w
  slice := by
    intro _ _ g z t _ _ hm
    change Mor.pull _ (C.page.map _ _) = _
    rw [C.slice g z t hm]
    exact pull_range_iso (board_iso ..) (board_spoke ..)
  gate w u e := by
    change Mor.pull _ (C.page.map _ _) = _
    rw [C.gate]
    exact pull_push_iso (board_iso ..) (board_spoke ..) _

open ArithmeticGeometry.Langlands.Adic

variable {q : ℕ} [Fact q.Prime] {Key : Drift q → Type*} {G : Type}
    {r : Slate G Key} {s : Shot r.q} {B : Bank T Key}
    (F : CellFlow (Z.step i) v x r s)

def boardFlow : CellFlow P' v y r s :=
  F.pull ((Z.R _).win_law v _).toExact (((Y).R _).win_law v _)
    (board h p x v) (fun a b => (board_iso h p x v a b).monic)

theorem boardFlow_push (u) :
    ((board h p x v).seg _ _).push ((boardFlow h p F).map u) =
      F.map (fun j => ((board h p x v).seg _ _).push (u j)) :=
  F.push_pull ((Z.R _).win_law v _).toExact (((Y).R _).win_law v _)
    (board h p x v) (fun a b => (board_iso h p x v a b).monic) _

variable {C F}

theorem Cell.Mail.aboard [Win.RoomAPI] (hf : C.Mail B r s F) :
    (C.aboard h p).Mail B r s (boardFlow h p F) :=
  fun k hk t ht a => F.match_pull _ _ _ ((Z.R _).win_law v _) (((Y).R _).win_law v _)
    (hf k hk t ht a) _ _ (C.aboard h p).page (fun _ _ => rfl)

theorem debit_boardFlow (u m) :
    debit (boardFlow h p F) u m = debit F u m := by
  rw [debit, ← gap_push_monic (board_iso h p x v _ _).monic, boardFlow_push]
  simp only [board_left, debit]

theorem Clears.aboard {Q : (Z.R i).Room (Z.clock i) v x} {a : s.B → Q} {b : Q}
    (hc : Clears F a b) :
    Clears (e := (Y).clock i) (Q := Q) (boardFlow h p F) a b := by
  intro _ _ _ _ _ _ _ _ d
  rw [debit_boardFlow]
  exact hc d

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
