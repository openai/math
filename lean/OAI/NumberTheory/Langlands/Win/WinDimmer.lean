module

public import OAI.NumberTheory.Langlands.Win.Room.WinRoomBasic
public import OAI.NumberTheory.Langlands.BT.Dimmer.DimmerBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.BT.Dimmer.DimmerRestrict

/-!
# Restricting along window embeddings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Win

variable {C : Ac.{0}} [Abel C] {X Y : Win C}

/-- Cutting down to a shorter initial interval commutes with embeddings. -/
lemma Exact.pull_cut_push (hx : Exact X) (hy : Exact Y) (f : Mor X Y)
    {a b c : ℝ} (h : a ≤ b) (k : b ≤ c) (hf : (f.seg b c).Monic)
    (U : Sb (X a c)) :
    (Y.ch a b a c).pull ((f.seg a c).push U) =
      (f.seg a b).push ((X.ch a b a c).pull U) := by
  have he : (f.seg a c).pull (Y.ch a b a c).range = (X.ch a b a c).range := by
    rw [(hy.cut h k).exact.range, (hx.cut h k).exact.range, ← Mor.ker_seq,
      ← f.seg_nat h le_rfl, hf.ker_seq]
  apply (hy.cut h k).monic.push_injective
  rw [Mor.push_pull, ← Mor.push_inf_pull, he, ← Mor.seq_push, ← f.seg_nat le_rfl k,
      Mor.seq_push, Mor.push_pull]

variable [Measured C] {c : Clock X} {d : Clock Y} {r s : ℝ}

/-- Compatibility for a morphism. -/
def RespectsMove (c : Clock X) (d : Clock Y) (f : Mor X Y) : Prop :=
  ∀ t {a b} (U : Sb (X a b)), d.move t ((f.seg a b).push U) =
    (f.seg (a+t) (b+t)).push (c.move t U)

variable (P : Room c r) (Q : Room d s) (f : Mor X Y)

def dimmer (hm : ∀ a b, (f.seg a b).Monic)
    (ht : RespectsMove c d f) : BT.Dimmer (0 : Q) (0 : P) where
  emb w x := Q.win w ((f.seg 0 w).push ((P.win w).symm x))
  le_iff {_ _ _} := by
    rw [OrderIso.le_iff_le, (hm _ _).push_le_push, OrderIso.le_iff_le]
  onto {w x} hx := by
    rw [map_top, Mor.push_top, ← OrderIso.symm_apply_le] at hx
    exact ⟨P.win w ((f.seg 0 w).pull ((Q.win w).symm x)), by
      rw [OrderIso.symm_apply_apply, Mor.push_pull, inf_eq_left.mpr hx,
        OrderIso.apply_symm_apply]⟩
  rk_emb {w} x := by
    rw [← mul_right_inj' w.property.ne', Q.len_win, ← P.len_win_symm]
    exact Length.sb_push_monic _ (hm ..) _
  layer_emb {w a v} h x := by
    rw [Q.layer_win_eq_iff h, ht]
    have hl : 0 ≤ 0+a := by simpa using h.nonneg
    have hm' : 0+a ≤ v.val+a := by simpa using v.property.le
    have hr : v.val+a ≤ w := by rw [add_comm]; exact h.end_le
    rw [P.law.toExact.pull_cut_push Q.law.toExact f (hl.trans hm') hr (hm ..),
      ← Mor.seq_push, ← f.seg_nat hl le_rfl, Mor.seq_push]
    exact congrArg _ ((P.layer_win_eq_iff h ..).mp (by simp))

variable {f} (hm : ∀ a b, (f.seg a b).Monic) (ht : RespectsMove c d f)

lemma dimmer_emb (w : PosReal) (u) :
    (dimmer P Q f hm ht).emb w (P.win w u) =
      Q.win w ((f.seg 0 w).push u) := by
  change Q.win _ ((f.seg 0 w).push ((P.win w).symm _)) = _
  rw [OrderIso.symm_apply_apply]

lemma dimmer_pull (w : PosReal) (u) :
    (dimmer P Q f hm ht).pull w (Q.win w u) =
      P.win w ((f.seg 0 w).pull u) := by
  refine (dimmer P Q f hm ht).emb_injective ?_
  rw [BT.Dimmer.emb_pull, ← map_top (P.win w), dimmer_emb, dimmer_emb, Mor.push_pull,
    Mor.push_top, map_inf]

include P

private lemma move_le (t : ℝ) {a b} {u v : Sb (X a b)} :
    c.move t u ≤ c.move t v ↔ u ≤ v := by
  rw [← P.lift_le, P.lift_move, P.lift_move, shift_le_shift_iff, P.lift_le]

private lemma onto_move (t : ℝ) {a b} (v : Sb (X (a+t) (b+t))) :
    ∃ u : Sb (X a b), c.move t u = v :=
  ⟨P.cut a b (BT.shift (P.lift v) (-t)), by rw [P.move_cut, shift_shift, neg_add_cancel,
    shift_zero, P.cut_lift]⟩

include Q ht in
private lemma RespectsMove.move_pull (t : ℝ) {a b} (u : Sb (Y a b)) :
    c.move t ((f.seg a b).pull u) =
      (f.seg (a+t) (b+t)).pull (d.move t u) := by
  apply eq_of_forall_le_iff
  intro z
  obtain ⟨v,rfl⟩ := onto_move P t z
  rw [move_le P, ← Mor.push_le_iff, ← Mor.push_le_iff, ← ht, move_le Q]

private lemma restrict_lift_zero {a b} (ha : a = 0) (hb : a < b)
    (u : Sb (Y a b)) :
    (dimmer P Q f hm ht).restrict (Q.lift u) =
      P.lift ((f.seg a b).pull u) := by
  subst a
  let w : PosReal := ⟨b,hb⟩
  have h := (dimmer P Q f hm ht).restrict_make ⟨0,w⟩ (Q.win w u)
  simpa only [BT.Frame.make, dimmer_pull, Room.val_win, shift_zero] using h

lemma dimmer_restrict_lift {a b} (u : Sb (Y a b)) :
    (dimmer P Q f hm ht).restrict (Q.lift u) =
      P.lift ((f.seg a b).pull u) := by
  rcases lt_or_ge a b with h|h
  · apply (shiftIso _ (-a)).injective
    change BT.shift _ _ = BT.shift _ _
    rw [← BT.Dimmer.restrict_shift, ← Q.lift_move, ← P.lift_move,
      ht.move_pull P Q]
    exact restrict_lift_zero P Q hm ht (by simp) (by linarith) _
  · rw [Q.lift_of_ge h, P.lift_of_ge h, BT.Dimmer.restrict_shift,
      BT.Dimmer.restrict_base]

end OAI.NumberTheory.Langlands.Win
