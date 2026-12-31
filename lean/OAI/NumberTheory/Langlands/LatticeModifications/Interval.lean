module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wash
public import OAI.NumberTheory.Langlands.Sq.SqSquare
public import OAI.NumberTheory.Langlands.Sq.SqLength

/-!
# Washing intervals (subquotients)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

variable {C D : Ac} [Abel C] [Measured C] [Abel D] [Measured D]
variable {X Y Z : C} {X' Y' Z' : D}

theorem sq_gap_push {q : Sq X Z} {T : C} {r : Sq Y T} {f g}
    (h : q.Square r f g) (U V) :
    gap (g.push U) V = gap (f.push (q.pull U)) (r.pull V) := by
  rw [← r.gap_pull, h.pull_push]
  rw [gap_eq, sup_assoc, sup_eq_right.mpr (r.lo_le_pull _), ← gap_eq]

theorem sq_rank {q : Sq X Z} {T : C} {r : Sq Y T} {f g}
    (h : q.Square r f g) : (len C).rk g = gap (f.push q.hi) r.lo := by
  simpa [gap, Sb.rk_bot, Sb.rk_eq, Length.rk] using sq_gap_push h ⊤ ⊥

namespace Wash

/-- The endpoints of the ambient chart specialize. -/
structure Paints (w : Wash X X') (q : Sq X Y) (q' : Sq X' Y') : Prop where
  lo : w q.lo = q'.lo
  hi : w q.hi = q'.hi

variable (w : Wash X X') (q : Sq X Y)

/-- Object represented by the washed interval. -/
def piece : D := Sq.piece (w q.lo) (w q.hi)

/-- Ambient chart of the washed interval. -/
def chart : Sq X' (w.piece q) := Sq.interval (w q.lo) (w q.hi)

theorem paints : w.Paints q (w.chart q) :=
  ⟨(Sq.interval_lo (w.monotone q.lo_le_hi)).symm, (Sq.interval_hi ..).symm⟩

namespace Paints

variable {w q} {q' : Sq X' Y'}

private theorem pull_aux (h : w.Paints q q') (U : Sb Y) :
    q'.pull (q'.push (w (q.pull U))) = w (q.pull U) := by
  rw [q'.pull_push, ← h.lo, ← h.hi,
    inf_eq_left.mpr (w.monotone <| q.pull_le_hi _),
    sup_eq_left.mpr (w.monotone <| q.lo_le_pull _)]

def sub (h : w.Paints q q') : Wash Y Y' where
  scale := w.scale
  scale_nonneg := w.scale_nonneg
  toFun U := q'.push (w (q.pull U))
  monotone := q'.push_mono.comp (w.monotone.comp q.pull_mono)
  map_top := q'.pull_injective (by rw [h.pull_aux]; exact h.hi)
  map_bot := q'.pull_injective (by rw [h.pull_aux]; exact h.lo)
  rk_apply U := by
    apply add_right_cancel (b := rk q'.lo)
    rw [← q'.rk_pull, h.pull_aux, w.rk_apply, q.rk_pull, mul_add, ← h.lo, w.rk_apply]

@[simp] theorem scale (h : w.Paints q q') : h.sub.scale = w.scale := rfl

theorem pull (h : w.Paints q q') (U : Sb Y) : q'.pull (h.sub U) = w (q.pull U) :=
  pull_aux h U

theorem seq (h : w.Paints q q') {r : Sq Y Z} {r' : Sq Y' Z'}
    (k : h.sub.Paints r r') :
    w.Paints (q.seq r) (q'.seq r') where
  lo := by rw [q.seq_lo, q'.seq_lo, ← h.pull, k.lo]
  hi := by rw [q.seq_hi, q'.seq_hi, ← h.pull, k.hi]

theorem seq_sub (h : w.Paints q q') {r : Sq Y Z} {r' : Sq Y' Z'}
    (k : h.sub.Paints r r') :
    (h.seq k).sub = k.sub := by
  apply RankMono.ext
  · rfl
  intro U
  apply (q'.seq r').pull_injective
  rw [(h.seq k).pull, q'.seq_pull, q.seq_pull, k.pull, h.pull]

variable {T : C} {T' : D} {v : Wash Z Z'} {r : Sq Z T} {r' : Sq Z' T'}
  {f : Mor X Z} {f' : Mor X' Z'} (h : w.Paints q q') (k : v.Paints r r')

include h k

theorem carries (a : w.Follows v f f') (b : q.Carries r f) :
    q'.Carries r' f' where
  lo := by rw [← h.lo, ← k.lo]; exact a.inc b.lo
  hi := by rw [← h.hi, ← k.hi]; exact a.inc b.hi

theorem follows (a : w.Follows v f f') {g g'}
    (b : q.Square r f g) (b' : q'.Square r' f' g') :
    h.sub.Follows k.sub g g' := by
  intro U
  rw [b'.push_le_iff, h.pull, k.pull]
  exact a.inc (b.push_le_iff.mp le_rfl)

end Paints

end Wash

end OAI.NumberTheory.Langlands.LatticeModifications
