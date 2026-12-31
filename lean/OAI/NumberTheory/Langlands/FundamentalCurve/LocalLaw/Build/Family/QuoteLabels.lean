module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Fence
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Test

/-!
# Single-label formulas
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open MeasureTheory Filter Set Topology

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
  {I : Type} [Fintype I]
namespace Family

variable (F : Family D)

/-- A uniform shape bound across boxes. -/
def Sized (p : Label D I) (r H : ℝ) : Prop :=
  ∀ {J : Type} [Fintype J] (w : Vec J) (q : Label D J), q.i ≠ q.j → q.f = p.f →
    (F.box w).Size q r H

theorem quote_sized (z : Vec I) {p : Label D I} {r H}
    (s : F.Sized p r H) (pn : p.i ≠ p.j)
    (hr : 0 < r) (hn : 0 ≤ H) (hz : z p.i / r ≤ z p.j)
    {c} (hc : z p.i * H ≤ c) :
    F.quote z [p] c = c - z p.i * sizeMass p := by
  let e := emb p.i p.j pn
  let y := z.along e
  have n : (0 : Two) ≠ 1 := by decide
  let q := Label.edge 0 1 n p.f (p.test.mono (subset_univ _))
  have g : Fence F y q (z p.i*H) := fence_of_size hr hn n hz (fun w => s w q n rfl)
  exact (F.quote_pad y [q] c z e (fun _ => rfl)).trans (g.quote hc)

/-- Self-label depth in age units. -/
def depth (p : Label D I) := ∫ x, p.f x ∂lam

omit [Fintype I] in
theorem depth_nonneg (p : Label D I) : 0 ≤ depth p :=
  integral_nonneg p.test.nonneg


theorem pre_axis {p : Label D I} (hp : p.i = p.j) (w : Vec I)
    {t} (ht : t ∈ Ico 0 (w p.i)) :
    ((F.box w).test p).pre ((F.box w).axis p.i t) =
      (F.box w).axis p.i (depth p + t) := by
  let v := w.set p.i _ (sub_pos.mpr ht.2)
  let E := F.erosion (w.agree p.i _ (sub_pos.mpr ht.2)) t _ ht.1 le_rfl (w.set_eq ..)
  have k : (F.box v).ker p = (F.box v).axis p.i (depth p) :=
    F.good.self _ v.pos p hp
  have e := E.ker p
  rw [k, E.axis_self, Box.axis_width, inf_top_eq,inf_top_eq,
    sup_eq_left.mpr ((F.box w).axis_mono _ (le_add_of_nonneg_left (depth_nonneg _)))] at e
  exact e.symm

section

variable [Unique I]

theorem axis_level (w z : Vec I) (i : I) (t : ℝ) :
    (F.cost w z).cut t = (F.box w).axis i (t / z i) := by
  rw [F.cut,Box.axis]
  congr 1
  ext x
  change -t ≤ z.linear x ↔ -(t / z i) ≤ x i
  rw [Subsingleton.elim i default, ← neg_div,div_le_iff₀ (z.pos _), Vec.linear,
    Fintype.sum_unique,mul_comm]


theorem pre_level (p : Label D I) (w z : Vec I)
    {t} (ht : t ∈ Ico 0 (w.span z p.i)) :
    ((F.box w).test p).pre ((F.cost w z).cut t) =
      (F.cost w z).cut (t+z p.i * depth p) := by
  rw [F.axis_level _ _ p.i,F.axis_level _ _ p.i, add_div,
    mul_div_cancel_left₀ _ (z.pos _).ne',add_comm _ (depth p)]
  exact F.pre_axis (Subsingleton.elim ..) _
    ⟨div_nonneg ht.1 (z.pos _).le,(div_lt_iff₀ (z.pos _)).mpr (by rw [mul_comm]; exact ht.2)⟩

theorem quote_one_axis (p : Label D I) (z : Vec I) (c) :
    F.quote z [p] c = max (c - z p.i * depth p) 0 := by
  let H := z p.i * depth p
  have hp : 0 ≤ H := mul_nonneg (z.pos _).le (depth_nonneg _)
  let m := max H |c|
  have hm : H ≤ m := le_max_left ..
  obtain ⟨lo,hi⟩ := abs_le.mp (show |c| ≤ m from le_max_right ..)
  have nn := hp.trans hm
  obtain ⟨U,-,u,f⟩ := stretch z p.i
  apply tendsto_nhds_unique ((F.tendsto_pay ..).comp u)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have t := (f.fringe m).mul_const (m-0)
  rw [zero_mul] at t
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ t
  filter_upwards [f.margin m] with n hn
  rw [Function.comp_apply,F.pay_cash,Real.norm_eq_abs]

  refine plateau hn le_rfl (by simpa) nn
    ((Clip.img_le ..).trans (sup_le (roll_mono hi _) (le_roll nn _))) (by simp) ?_
  intro s hs
  have ss : s ∈ Ico 0 ((U n).span z p.i) :=
    ⟨by linarith only [hs.1,(U n).rest_nonneg z p.i,nn], by linarith only [hs.2,nn]⟩
  change gap ((F.cash (U n) z p c).cut s) _ = _
  rw [gap_cash,RMap.gap_img,F.pre_level _ _ _ ss,
    F.plateau_base _ _ p.i (Vec.inside hs c 0 (by linarith) hi)
      (Vec.inside hs H 0 (by linarith) hm), add_sub_add_left_eq_sub]

end

theorem quote_self (p : Label D I) (hp : p.i = p.j) (z : Vec I) (c) :
    F.quote z [p] c = max (c - z p.i * depth p) 0 := by
  let e : Unit ↪ I := ⟨fun _ => p.i,fun _ _ _ => Subsingleton.elim ..⟩
  let q : Label D Unit := ⟨(),(),p.f,p.test.mono (fun _ h _ => h hp)⟩
  have eq : q.map e = p := Label.ext rfl hp rfl
  have h := F.quote_pad (z.along e) [q] c z e (fun _ => rfl)
  rw [List.map_singleton,eq,F.quote_one_axis q] at h
  exact h

end Family
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
