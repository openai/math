module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Earn.Sections.Section
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Earn.Idle
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Earn.Attain
import OAI.NumberTheory.Langlands.AR.Boxes.BoxesBasic
import OAI.NumberTheory.Langlands.AR.Boxes.BoxesPrice
import OAI.NumberTheory.Langlands.AR.Hom.HomBasic
import OAI.NumberTheory.Langlands.Length.LengthBipro

/-!
Dual sections from the identity ladder.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Earn
open AR AR.Boxes
open scoped Ac

variable {I V : Type} {n : I → ℝ} [Fintype V] {e : V → I}

private theorem fill
    {Ω : Type} {Z : Ladder n Ω} {L : Panel.Law Ω} (h : Z.Good L)
    {M : Boxes e (Z.R 0)} (hm : M.Proper Z 0)
    (X) {a b} (hab : a ≤ b) (hb : Boxes.degree n e b = 0) :
    (bipro.desc fun v => M.read v X a (a v) (b v)).IsIso := by
  have ha : 0 ≤ Boxes.degree n e a :=
    hb.ge.trans (neg_le_neg (dot_mono (R := Z.R 0) hab))
  let f v := M.read v X a (a v) (b v)
  have hl : len M.C (bipro fun v => M.base v ((Z.R 0).win (e v) X (a v) (b v))) =
      len M.C (M.box X a) := by
    rw [Length.apply_bipro, hm.len, max_eq_left ha]
    have he : Boxes.degree n e a = dot n e (fun v => b v - a v) := by
      rw [dot_sub]
      simp [Boxes.degree] at hb
      rw [hb, zero_sub]
      rfl
    rw [he, ← dot_mul, dot]
    exact Finset.sum_congr rfl fun v _ => by
      rw [(hm.scales v).len_mul, AR.len_win, max_eq_left (sub_nonneg.mpr (hab v))]
  have hr : (len M.C).rk (bipro.desc f) = len M.C (M.box X a) := by
    change rk (bipro.desc f).range = _
    apply le_antisymm
    · exact (rk_mono le_top).trans_eq (Sb.rk_top _)
    · have he : Finset.univ.sup (fun v => (f v).range) ≤ (bipro.desc f).range :=
        Finset.sup_le fun v _ => by
          rw [← bipro.incl_desc f v, Mor.range_seq]
          exact Mor.push_le_range ..
      refine le_trans ?_ (rk_mono he)
      rw [rk_floor hm h hab, hb, max_self, sub_zero, hm.len]
  rw [Mor.isIso_iff, (len_faithful _).monic_iff, (len_faithful _).epic_iff]
  exact ⟨hr.trans hl.symm, hr⟩

public theorem sections_of_boxes (boxes : BoxesThm)
    (he : Function.Injective e) (R : AR n) (flat : R.Flat) (s : R.Stationary) :
    ∃ M : Boxes e R, Sections M := by
  obtain ⟨o, L, hv, hs⟩ := idle R
  let Z : Ladder n Unit := ⟨fun _ => R, fun _ => s, fun _ => ⟨.id R, o⟩⟩
  have h : Z.Good L :=
    ⟨fun _ => flat, fun _ => hv, fun _ => Hom.clocks_id s, fun _ => hs⟩
  obtain ⟨M, _, _, _, _, _, _, _, _, hm, _⟩ := boxes he Z L h
  refine ⟨M, hm.scales, hm.len, hm.ch, hm.natural, ?_, fill h hm⟩
  intro X a t D ha ht
  have hid : climb (Hom.id R) D = D := funext fun _ => Hom.winSub_id _
  have hprice (k : ℕ) : ∀ i, drill Z k i X D = ⨅ U, score D U := by
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro i
      rw [drill]
      change drill Z k (i+1) X (climb (Hom.id R) D) = _
      rw [hid, ih]
  rw [hm.span D ha ht, price]
  simp only [hprice, iInf_const]
  exact minimum_score D he ha

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Earn
