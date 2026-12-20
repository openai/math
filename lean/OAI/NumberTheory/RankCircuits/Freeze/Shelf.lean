module

public import OAI.NumberTheory.RankCircuits.Freeze.Museum

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Arena Square HX Crystal.Deck Tunnel Harp Dynamo Hearth VF St

set_option synthInstance.maxSize 4096

variable {g : Scale} {z : Archive} {s : Slot}

variable [PlaceAPI]
variable [Rails]
variable [z.Ukulele] [z.Printer] [z.Airtime]
variable [z.Weld] [z.RichHarp]

set_option linter.unusedSectionVars false
variable [SQ.Passage]

open HX.Obj

private theorem shelf_small (lo : gS ≤ g) (hi : g ≤ Camp.main.G) (good : s.Good gS)
    {u : Camp.main.G.R} {w δ : g.R} (b : g.res ((Q 8000)⁻¹) ≤ δ)
    (e : u =ₐ[Camp.main.G.res gS.v] 0)
    (k : g.Tiny ((u / Camp.main.G.res s.mu).val - w.val)) : w ≤ δ := by rtrop

theorem shelf {o : Output z} (d : Dawn o) (good : s.Good gS)
    (lo : gS ≤ g) (hi : g ≤ Camp.main.G)
    (T : Torch z) {hs : z.main.Live s} {p}
    (x : (wharfAt z s hi).Projects (o.Y s) p)
    {δ : g.R} (b : g.res ((Q 8000)⁻¹) ≤ δ) :
    (T.reefAt hs hi).Calm p δ := by
  rw [T.reefAt_calm]
  intro a h
  let i := z.main.ver s (z.main.scalar a)
  have m : (QS 31000000).Mod (z.main.price (z.main.scalar a)) := by
    trop only [h,z.main.price_scalar_le_weil a,z.main_n]
  have e : (o.Y s).leak i (o.Y s) =ₐ[z.main.G.res gS.v] 0 := by as_aux_lemma =>
    layer t
    rcases le_or_gt t (-amplitude) with r|r
    · left; rw [(d.boxY s).low r]; simp
    rcases le_or_gt t amplitude with k|k
    · have n := ((d.stable31 (s:=s) (by trop only [good]) t).scalar a m).tiny
      right; unfold i; exact ⟨by rtrop only [n],by rtrop only [r,k]⟩
    left; rw [(d.boxY s).high k]; simp
  have u := (wharfAt z s hi).reads_iff.mp (x.leak_left i x rfl)
  change g.Tiny (((o.Y s).leak i (o.Y s) / (z.stageView s).unit).val - (p.leak i p).val) at u
  rw [z.unit_stageView (by trop only [good])] at u
  change p.leak i p ≤ δ
  exact shelf_small lo hi good b e u

end OAI.NumberTheory.RankCircuits.Igneous.Freeze
