module
public import OAI.NumberTheory.RankCircuits.Rich.Tactic.Convex
public import OAI.NumberTheory.RankCircuits.Rich.Tactic.Refine

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

open Growth Oracle Scale.R

variable {G H : Scale} {I : Obj} {f : I → G.R}

namespace Reward

private theorem sqrt_sq {x : G.R} (hx : x < 0) :
    (-x).sqrt^2 = -x := by
  rw [(-x).sqrt_props.2, max_eq_left (neg_pos.mpr hx).le]

private theorem denom_pos {x : G.R} (hx : x < 0) :
    0 < 2 * (-x).sqrt := by
  have h := (-x).sqrt_props.1
  have p := sqrt_sq hx
  rcases h.eq_or_lt with e|e
  · rw [← e] at p; linarith
  · exact mul_pos (by norm_num) e

private theorem tangent {x y : G.R} (hx : x < 0) (hy : y < 0) :
    - (-x).sqrt + (2 * (-x).sqrt)⁻¹ * (y-x) ≤ - (-y).sqrt := by
  rw [inv_mul_eq_div,← le_sub_iff_add_le',div_le_iff₀ (denom_pos hx)]
  linarith [sqrt_sq hx,sqrt_sq hy,sq_nonneg ((-x).sqrt - (-y).sqrt)]

private theorem bounded (hf : Reward f) (a b : G.R) (ab : a ≤ b)
    (bound : ∀ i, f i ∈ Set.Icc a b) (hb : b < 0) :
    Reward (fun i => - (-f i).sqrt) := by
  have hp j := denom_pos ((Scale.probeMesh_bounds ab j).2.trans_lt hb)
  refine hf.of_tangent (fun x => - (-x).sqrt) (fun x => (2 * (-x).sqrt)⁻¹)
    a b ab bound ?_ ?_ ?_ ?_

  · exact fun _ hx => inv_nonneg.mpr (denom_pos (hx.2.trans_lt hb)).le
  · exact fun _ hx _ hy => tangent (hx.2.trans_lt hb) (hy.2.trans_lt hb)
  · rich
  · exact (Global.inv (by rich) (fun j => (hp j).ne')).legal

private theorem low_bounded [Nonempty I] (hf : Reward f) (nn : ∀ i, f i ≤ 0)
    (low : Low H) (gap : G < H) :
    ∃ g : I → H.R, Reward g ∧ (∀ i, (g i).val =ₐ[G.v] (f i).val) ∧
      ∃ a b, (∀ i, g i ∈ Set.Icc a b) ∧ b < 0 := by
  obtain ⟨g,hg,e⟩ := hf.refined low gap.le
  obtain ⟨j,maxg⟩ := hg.exists_max
  let c := Max.max (g j) 0
  have tiny : G.Tiny c.val := by
    have n : (f j).val ≤ 0 := nn j
    unfold c
    rw [val_max,val_zero]
    trop only [n,e j]
  let b := H.res (-H.v⁻¹)
  have eb : -H.v⁻¹ =ₐ[H.v] b.val := Scale.res_approx (by trop)
  let z i := g i - c + b
  have ez i : (z i).val =ₐ[G.v] (f i).val := by
    unfold z
    rw [val_add,val_sub]
    trop only [tiny,eb,gap,e i]
  refine ⟨z, (hg.sub (.const _)).add (.const _),ez,H.res (-H.v),b,fun i => ⟨?_,?_⟩,?_⟩
  · exact Scale.R.le_iff.mpr (by
      trop only [gap,ez i,Scale.res_approx (show H.Mod (-H.v) by trop)])
  · exact add_le_of_nonpos_left (sub_nonpos.mpr ((maxg i).trans (le_max_left ..)))
  · exact Scale.R.lt_iff.mpr (by rw [val_zero]; trop only [eb])

private theorem approx_sqrt {x : G.R} {y : H.R} (e : y.val =ₐ[G.v] x.val) :
    (- (-y).sqrt).val =ₐ[G.v] (- (-x).sqrt).val := by
  have ne : G.res (-y).val = -x := Scale.res_eq (by rw [val_neg,val_neg]; trop only [e])
  have mod : G.Mod (-y).val := by rw [val_neg]; trop only [e]
  have sq : G.res (hsqrt (-y).val) = (-x).sqrt := by rw [Scale.res_sqrt mod,ne]
  rw [← sq,val_neg,val_neg,val_sqrt]
  trop only [Scale.res_approx (show G.Mod (hsqrt (-y).val) by trop only [mod])]

theorem neg_sqrt (hf : Reward f) (nn : ∀ i, f i ≤ 0) :
    Reward (fun i => - (-f i).sqrt) := by
  cases isEmpty_or_nonempty I
  · exact (Reward.const (G := G) 0).congr isEmptyElim
  by_cases l : Low G
  · obtain ⟨H,gap,low⟩ := l.exists_gt
    obtain ⟨g,hg,e,a,b,h,k⟩ := low_bounded hf nn low gap
    have ab := h (Classical.ofNonempty : I)
    exact (bounded hg a b (ab.1.trans ab.2) h k).coarsen gap.le (fun i => approx_sqrt (e i))
  · exact (hf.global_of_high l).neg.sqrt.neg.reward

end Reward

/-- The square root preserves nonnegative penalties. -/
@[rich] theorem Penalty.sqrt (nn : ∀ i, 0 ≤ f i) (hf : Penalty f) :
    Penalty (fun i => (f i).sqrt) :=
  (Reward.neg_sqrt hf (fun i => neg_nonpos.mpr (nn i))).congr (fun i => by rw [neg_neg])

end OAI.NumberTheory.RankCircuits.NSA
