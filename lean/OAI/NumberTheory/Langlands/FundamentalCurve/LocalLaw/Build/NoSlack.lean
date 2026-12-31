module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Fence

/-!
# Sharpening cover from equality in the quoted bound
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open MeasureTheory Filter Set Topology

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
open Family

def slack (F : Family D) (p : Label D Two) (w : Vec Two) (t c : ℝ) :=
  gap ((F.cost w 1).cut t) (((F.box w).test p).img ((F.cost w 1).cut (t+c)))

variable {F : Family D} {p : Label D Two} {w v : Vec Two} {t c : ℝ}

theorem slack_le (hd : p.i ≠ p.j)
    (e : Agree w v p.i)
    (hw : t+c ≤ w p.i)
    (s : ℝ) (lo : t ≤ s) (hi : s-t + w p.i ≤ v p.i) :
    slack F p w t c ≤ slack F p v s c := by
  let E := F.erosion e (s-t) _ (sub_nonneg.mpr lo) hi (by ring)
  have u := F.lift_cut E 1 (s+c)
  have l := F.lift_cut E 1 s
  rw [Vec.one_apply,one_mul, show s+c-(s-t) = t+c by ring,
    inf_eq_left.mpr (F.level_axis hd v (by rw [Vec.one_apply]; linarith))] at u
  rw [Vec.one_apply,one_mul,show s-(s-t) = t by ring] at l
  unfold slack
  rw [← E.gap_lift,E.img,u,l,RMap.img_sup,sup_assoc,
    sup_eq_right.mpr (RMap.img_le ..),gap_sup_left le_sup_right]
  exact (gap_mono_left inf_le_left _).trans (gap_anti_right le_sup_left _)


theorem Fence.slack_le_quote {H} (h : Fence F 1 p H)
    (hw : t+c ≤ w p.i) (hc : 0 ≤ c) :
    c - sizeMass p + slack F p w t c / w p.j ≤ F.quote 1 [p] c := by
  let r := c - sizeMass p + slack F p w t c / w p.j
  let m := max (max c H) (max t (w p.i - t))
  have cm : c ≤ m := le_trans (le_max_left ..) (le_max_left ..)
  have hm : H ≤ m := le_trans (le_max_right ..) (le_max_left ..)
  have tm : t ≤ m := le_trans (le_max_left ..) (le_max_right ..)
  have wm : w p.i - t ≤ m := le_trans (le_max_right ..) (le_max_right ..)
  let d := w p.j + 2*m
  have f : Tendsto (fun n : ℝ => d/n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have lim := ((tendsto_const_nhds (x := (1:ℝ))).sub f).mul_const r
  rw [sub_zero,one_mul] at lim
  apply le_of_tendsto lim
  filter_upwards [f.eventually (gt_mem_nhds zero_lt_one), eventually_gt_atTop 0] with n fn pn
  let v := w.set p.i n pn
  have e : Agree w v p.i := (w.agree p.i n pn).symm
  have ej := e.symm _ h.distinct.symm
  have ei : v p.i = n := w.set_eq ..
  have eq : v.fringe 1 p.i m = d/n := by
    rw [Vec.fringe,rest_two h.distinct,Vec.span, Vec.one_apply,Vec.one_apply,
      one_mul,one_mul,ej,ei]
  rw [← eq] at fn ⊢

  refine le_trans ?_ (F.pay_le _ _ _ v)
  rw [F.pay_cash]
  apply Family.plateau_lo fn
  intro s hs
  rw [h.cash hc cm hm hs, F.token_two _ _ h.distinct,Vec.one_apply,div_one,one_mul,ej]
  dsimp only [r]
  rw [mul_add,mul_div_cancel₀ _ (w.pos _).ne']
  obtain ⟨lo,hi⟩ := hs
  rw [Vec.span,Vec.one_apply,one_mul] at hi
  exact add_le_add le_rfl (slack_le h.distinct e hw s
    (by linarith [v.rest_nonneg 1 p.i]) (by linarith))

theorem Fence.sharp {H} (h : Fence F 1 p H) (hc : 0 ≤ c)
    (k : F.quote 1 [p] c ≤ c - sizeMass p)
    (hw : t+c ≤ w p.i) :
    (F.cost w 1).cut t ≤ ((F.box w).test p).img ((F.cost w 1).cut (t+c)) := by
  have j := (h.slack_le_quote hw hc).trans k
  have q : slack F p w t c / w p.j ≤ 0 := by linarith
  rw [div_le_iff₀ (w.pos _),zero_mul] at q
  exact gap_nonpos.mp q

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
