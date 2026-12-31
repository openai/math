module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Slide
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Slab

/-!
# Sliding at a tie
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open MeasureTheory Filter Set Topology

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
  {I : Type} [Fintype I]

theorem Fence.prefix_cost {F : Family D} {p : Label D Two} {z : Vec Two} {c}
    (g : Fence F z p c) (w : Vec Two) (a) :
    (F.box w).ker p ⊓ (F.box w).axis p.j a ≤ (F.cost w z).cut (c + z p.j * a) := by
  rcases le_or_gt a 0 with h | h
  · rw [Box.axis_bot _ _ h,inf_bot_eq]
    exact bot_le
  rcases le_or_gt a (w p.j) with k | k
  · let v := w.set p.j a h
    let E := F.erosion (w.agree p.j a h) 0 a le_rfl k (by simp)
    have s := F.lift_cut E z (c + z p.j*a)
    rw [mul_zero,sub_zero] at s
    have r := E.mono (g.cut v)
    rw [E.ker, show v p.j = a from w.set_eq .., s, Box.axis_zero,sup_bot_eq] at r
    exact r.trans inf_le_left
  · exact inf_le_left.trans ((g.cut w).trans ((F.cost w z).mono
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left k.le (z.pos _).le))))

theorem Fence.glide {F : Family D} {p : Label D Two} {z : Vec Two} {c}
    (g : Fence F z p c) (w r : Vec Two) (h : r p.j = z p.j) :
    F.Glide p w z r c (z p.i * w p.i) where
  cover _ k := g.covers k
  kernel t := by
    have l := g.prefix_cost w (t / z p.j)
    rw [mul_div_cancel₀ _ (z.pos _).ne',add_comm] at l
    exact (inf_le_inf le_rfl (F.level_axis g.distinct.symm w
      (by rw [h,mul_div_cancel₀ _ (z.pos _).ne']))).trans l

namespace Slab

variable (F : Family D) {p : Label D I} {c} (s : Slab p 0 c)
  {z : Vec I} (xi : z p.i = 1) (xj : z p.j = 1)
include s

omit [Fintype I] in
theorem sized : F.Sized p 1 c := by
  intro J _ w q d e
  have h := F.good.bound_slice s.pp 0 1 one_pos (by simp) _ w.pos q d
    (by rw [e]; exact s.supp) (c / period D) (by rw [e]; exact s.bound)
  rwa [mul_div_cancel₀ _ s.pp.ne'] at h

include xi xj

theorem shift (w : Vec I) (t) :
    ((F.box w).test p).img ((F.cost w z).cut (t+c)) ≤ (F.cost w z).cut t := by
  have q := F.quote_sized z (s.sized F) s.dist one_pos s.nn (by rw [xi,xj,div_one])
    (by rw [xi,one_mul] : z p.i * c ≤ c)
  rw [xi,one_mul,s.mass F,sub_self] at q
  have h := (F.pay_le z [p] c w).trans_eq q
  rw [F.pay_cash] at h
  have k := Flag.le_iff.mp (gap_eq_zero.mp (h.antisymm (gap_nonneg ..))) t
  rw [Family.cash,Family.act,Ground.cut_img,Flag.cut_roll] at k
  exact le_sup_left.trans k

theorem glide (w r : Vec I) (h : Agree r z p.i) :
    F.Glide p w z r c (z p.i * w p.i) := by
  let e := emb p.i p.j s.dist
  let y := z.along e
  have n : (0 : Two) ≠ 1 := by decide
  let q := Label.edge 0 1 n p.f (p.test.mono (subset_univ _))
  have g : Fence F y q c := by
    have k : Fence F y q (z p.i*c) := fence_of_size one_pos s.nn n
      (show z p.i / 1 ≤ z p.j by rw [xi,xj,div_one])
      (fun v => s.sized F v q n rfl)
    rwa [xi,one_mul] at k
  exact Family.glide_pad e q w z r (fun j hj => h _ (by rintro rfl; exact hj ⟨0,rfl⟩))
    (g.glide _ _ (h _ s.dist.symm))

end Slab
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
