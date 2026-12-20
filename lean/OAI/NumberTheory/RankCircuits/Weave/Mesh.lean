module
public import OAI.NumberTheory.RankCircuits.Lens.Grid

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096


namespace RateGrid
open scoped Tally

variable {G : Scale}

theorem fraction_mono {x y : ℝˢ} (h : x ≤ y) (i : Index G) :
    fraction x i ≤ fraction y i := by
  unfold fraction
  apply mul_le_mul_of_nonneg_left _ (N_pos G).le
  rtrop [bounds i]

/-- Right mesh sum on width y never exceeds left mesh sum on
width x, provided integrand decreases and vanishes past x. -/
theorem right_le_left (f : ℝˢ → G.R) {x y : ℝˢ}
    (px : 0 < x) (py : 0 < y)
    (mx : G.Mod x) (my : G.Mod y)
    (mono : Antitone f) (nn : ∀ a, 0 ≤ f a) (fx : f x = 0)
    (lf : Legal f := by legal) :
    G.res y * avg G (fun i => f (y*r i)) ≤
    G.res x * avg G (fun i => f (x*l i)) := by
  let q (t : ℝˢ) := (y*t)/x
  have lq : Legal q := by unfold q; legal
  have qm : Monotone q := fun _ _ h => by unfold q; cash
  have q0 : q 0 = 0 := by simp [q]
  let P (t : ℝˢ) := G.res x * avg G (fun j => fraction (q t) j * f (x*l j))
  have lp : Legal P := by unfold P; legal
  have xp : 0 ≤ G.res x := by rtrop
  refine le_trans (b := P 1 - P 0) ?_ ?_
  swap
  · unfold P; focus_sum
    intro j
    cash only [xp,nn (x*l j),fraction_bounds (q 1) j,fraction_bounds (q 0) j]
  rw [telescope P]
  focus_sum
  intro i
  obtain ⟨lo,lr,hi,-⟩ := bounds i
  have v :
      G.res x * (avg G (fraction (q (r i))) - avg G (fraction (q (l i)))) * f (y*r i)
      ≤ P (r i) - P (l i) := by
    unfold P; focus_sum
    intro j
    have s := fraction_mono (qm lr.le) j
    rcases le_total (q (r i)) (l j) with m|m
    · rw [fraction_zero m,fraction_zero ((qm lr.le).trans m)]
      simp
    · have : x*l j ≤ y*r i := by unfold q at m; cash
      cash only [xp,s,mono this]
  apply le_trans _ (mul_le_mul_of_nonneg_left v (N_pos G).le)
  rcases le_total x (y*r i) with m|m
  · rw [le_antisymm ((mono m).trans_eq fx) (nn _)]; simp
  have h₁ : q (r i) ≤ 1 := by unfold q; cash
  have h₂ := qm lr.le
  have h₃ : 0 ≤ q (l i) := q0 ▸ qm lo
  rw [avg_fraction G (h₃.trans h₂) h₁,avg_fraction G h₃ (h₂.trans h₁)]
  have xq (t : ℝˢ) (mt : G.Mod t) (mq : G.Mod (q t)) :
      G.res x * G.res (q t) = G.res y * G.res t := by
    rw [←Scale.res_mul mx mq,←Scale.res_mul my mt]; congr 1; unfold q; cash
  rw [mul_sub,xq (r i) (by trop) (by trop),xq (l i) (by trop) (by trop)]
  apply le_of_eq
  linear_combination -G.res y * f (y*r i) * step i

theorem left_eq_left (f : ℝˢ → G.R) {g : Scale} (h : g < G) {x y : ℝˢ}
    (px : 0 < x) (py : 0 < y)
    (mx : g.Mod x) (my : g.Mod y)
    (mono : Antitone f) (nn : ∀ a, 0 ≤ f a) (fx : f x = 0) (fy : f y = 0)
    (mf : g.Mod (f 0))
    (lf : Legal f := by legal) :
    (G.res x * avg G (fun i => f (x*l i))).val =ₐ[g.v]
    (G.res y * avg G (fun i => f (y*l i))).val := by
  have cmp (z : ℝˢ) (m : g.Mod z) (v : f z = 0) :
      (G.res z * avg G (fun i => f (z*l i))).val =ₐ[g.v]
      (G.res z * avg G (fun i => f (z*r i))).val := by
    rw [lag (fun t => f (z*t)), mul_zero,mul_one,v,mul_add]
    rtrop [tiny_inverse G h]
  rtrop only [cmp x mx fx, cmp y my fy,
    right_le_left f px py (by trop) (by trop) mono nn fx,
    right_le_left f py px (by trop) (by trop) mono nn fy]

end RateGrid
end OAI.NumberTheory.RankCircuits.Square
