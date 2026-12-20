module

public import OAI.NumberTheory.ShaFiniteness.Cross.Flag

/-!
# Reference cut and sliding mask

The enlarged mask always includes the ripe price cut: its sections
already project onto the corresponding cut in vertical readout.
At the **later** time of each step, sections hit the increment in
enlarged mask, by folded reach.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Cross.Run
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits Stage Stage.Obj Function

variable {D : Script} [TapeTheory] [FlagTheory.{1}]
    {S : FS D} {p q : Nat.Primes} {R : S.Dose p} {s : S.menu} {d : ℝ}
    (r : Run R s q d)

variable [BasicPriceTheory]

include r in
theorem cap_price :
    InCap (s.val.width - r.T) 0 R.price := by
  rw [InCap, anchor_le_iff, le_anchor_iff]
  constructor
  · apply Subtype.ext
    rw [R.cut_price, S.tape.hn_top (by linarith only [r.long])]
    rfl
  · intro a ha
    apply Subtype.ext
    rw [R.cut_price, S.tape.hn_bot _ (by linarith)]
    rfl

omit [TapeTheory] [FlagTheory] [BasicPriceTheory] in
theorem push_cap {X Y : Type*} [Flags X] [Flags Y] {f : Obj X → Obj Y} {c : ℝ}
    (h : Push c f) {x : X} {a b} (hx : InCap a b x) : InCap a b (push f x : Y) := by
  constructor
  · rw [← h.push_anchor]
    exact h.push_mono hx.1
  · rw [← h.push_anchor]
    exact h.push_mono hx.2

theorem cap_quote : InCap (s.val.width - r.T) 0 (R.quoteOn s) :=
  push_cap (S.embed_realize s).toPush r.cap_price

def refCut (j : r.Time) :=
  S.tape.hn R.hist (r.time j - s.val.width)

omit [BasicPriceTheory] in
theorem fine_refCut (j) : S.Fine (r.refCut j) :=
  (R.stored.nice_hn _).toFine

variable (M : (S.slot s).obj.Cut)

theorem slide_eq (j) :
    r.slide M j = M ⊔ S.view s (r.refCut j) := by
  rw [slide, Mesh.mask, R.cut_quoteOn, neg_sub, refCut]

theorem slide_zero : r.slide M 0 = ⊤ :=
  r.mask_zero r.cap_quote M

theorem slide_last : r.slide M (.last _) = M :=
  r.mask_last s.val.width_pos r.cap_quote M

theorem piece_le (j k) :
    r.piece (r.refCut k) j ≤ (r.path.ev j).comap (r.slide M k) := by
  rw [← Hom.gc]
  exact (r.ev_piece_le (r.fine_refCut k) j).trans (by rw [r.slide_eq]; exact le_sup_right)

theorem hit (i : Fin r.grid.n) :
    (r.path.ev i.castSucc).map ((r.path.ev i.castSucc).comap (r.slide M i.castSucc)) ⊔
      r.slide M i.succ = r.slide M i.castSucc := by
  apply le_antisymm
  · exact sup_le (((r.path.ev _).gc ..).mpr le_rfl)
      (r.anti_slide M Fin.castSucc_lt_succ.le)
  · let j := i.castSucc
    have h : S.view s (r.refCut j) ≤ (r.path.ev j).map (r.piece (r.refCut j) j) := by
      rw [r.ev_piece]
      exact r.facts.reaches (sub_add_cancel (r.time j) _).le
    conv_lhs => rw [r.slide_eq]
    exact sup_le ((r.le_slide M i.succ).trans le_sup_right)
      ((h.trans ((r.path.ev _).map_mono (r.piece_le M j j))).trans le_sup_left)

theorem lower_output (i : Fin r.grid.n) :
    S.tape.read q d (r.refCut i.succ) ≤ r.output M i := by
  have ho : S.tape.Opt R.hist (r.time i.succ - s.val.width) (r.refCut i.succ) :=
    S.tape.opt_hn ..
  have hw : r.time i.succ - s.val.width + d ≤ r.time i.castSucc := by
    rw [← r.step_eq]
    linarith [s.val.width_pos]
  rw [← ho.digit_sec r.away r.pos.le hw, ← r.digit_piece]
  exact (r.path.digit i).map_mono (r.piece_le M _ _)

omit [BasicPriceTheory] in
theorem upper_output (i : Fin r.grid.n) :
    r.output M i ≤ S.tape.read q d (S.tape.hn R.hist (r.time i.castSucc)) := by
  refine le_trans ?_ (r.digit_piece_le (S.tape.small_hn R.hist _) i)
  rw [r.piece_hn]
  exact (r.path.digit i).map_mono le_top

end OAI.NumberTheory.ShaFiniteness.Cross.Run
