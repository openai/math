/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.RSum
public import OAI.NumberTheory.RankCircuits.Flags.MeanValue

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena.Pt

open NSA

variable {g : Scale} {A B : Arena g} {V : A.Obj} {U : B.Obj}
    (X Y : V.Pt) (Z W : U.Pt)

/-- Weighted version of `tail_change_le`, with error. -/
theorem tail_change_le_weights {a b c d E : g.R} (hab : a ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : ∀ t, a ≤ t → t ≤ b → c * X.owe Y t ≤ d * Z.owe W t + E) :
    c * (X.tail Y b ^ 2 - X.tail Y a ^ 2) ≤
      d * (Z.tail W b ^ 2 - Z.tail W a ^ 2) + 2 * (b-a) * E := by
  let f t := (c * X.tail Y t ^ 2 - d * Z.tail W t ^ 2) - 2 * t * E
  suffices f b ≤ f a by cash
  apply Scale.mean_value_sq hab f (by unfold f; legal) (c * V.mass)
  intro x y hx hy hb
  cash only [mul_le_mul_of_nonneg_left (X.tail_sq_upper Y x y) hc,
    mul_le_mul_of_nonneg_left (Z.tail_sq_lower W x y) hd,
    mul_le_mul_of_nonneg_left (h x hx (hy.trans hb)) (sub_nonneg.mpr hy)] unfold [f]

/-- Weighted tail mean value. The one-sided statement with witness
is convenient for through-scale estimates. -/
theorem exists_tail_change_le_weights {a b c d : g.R}
    (hab : a ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ∃ t, a ≤ t ∧ t ≤ b ∧
      c * (X.tail Y b ^ 2 - X.tail Y a ^ 2) ≤
        d * (Z.tail W b ^ 2 - Z.tail W a ^ 2) + 2 * (b-a) * (c * X.owe Y t - d * Z.owe W t) := by
  obtain ⟨t,_,h⟩ := (Scale.covered_Icc (fun _ : fixed Unit => a) (fun _ => b)
    (by legal) (by legal) (fun _ => hab)).max
      (fun _ s => c * X.owe Y s - d * Z.owe W s) (by legal)
  refine ⟨t (std ()),(t (std ())).property.1,(t (std ())).property.2,
    tail_change_le_weights X Y Z W hab hc hd (fun s hs hb => ?_)⟩
  rw [← sub_le_iff_le_add']
  exact h (std ()) ⟨s,hs,hb⟩

/-- Single squared tail via lower anchor shift where the left tail is zero. -/
theorem exists_tail_sq_le_weights {a b c d : g.R}
    (hab : a ≤ b) (ha : X.tail Y a = 0) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ∃ t, a ≤ t ∧ t ≤ b ∧
      c * X.tail Y b ^ 2 ≤
        d * Z.tail W b ^ 2 + 2 * (b-a) * (c * X.owe Y t - d * Z.owe W t) := by
  obtain ⟨t,l,u,e⟩ := exists_tail_change_le_weights X Y Z W hab hc hd
  rw [ha] at e
  exact ⟨t,l,u,by cash⟩

theorem tail_sq_le_of_owe_le_mul {c : g.R} (hc : 0 ≤ c) (b : g.R)
    (h : ∀ t, t ≤ b → X.owe Y t ≤ c * Z.owe W t) :
    X.tail Y b ^ 2 ≤ c * Z.tail W b ^ 2 := by
  obtain ⟨r,_,hr⟩ := X.exists_box
  obtain ⟨s,_,hs⟩ := Y.exists_box
  let a := min b (-r-s)
  have le : a ≤ b := min_le_left ..
  obtain ⟨t,_,ht,p⟩ := exists_tail_sq_le_weights X Y Z W le
    (hr.tail_zero hs (by cash)) zero_le_one hc
  cash -zeta only [p,h t ht,le]

theorem d_sq_le_of_owe_le_mul {c : g.R} (hc : 0 ≤ c)
    (h : ∀ t, t ≤ 0 → X.owe Y t ≤ c * Z.owe W t)
    (k : ∀ t, t ≤ 0 → Y.owe X t ≤ c * W.owe Z t) :
    X.d Y ^ 2 ≤ c * Z.d W ^ 2 := by
  have l := X.tail_sum Y 0
  have u := Z.tail_sum W 0
  simp only [neg_zero,shift_zero] at l u
  rw [← l,← u,mul_add]
  exact add_le_add (tail_sq_le_of_owe_le_mul X Y Z W hc 0 h)
    (tail_sq_le_of_owe_le_mul Y X W Z hc 0 k)

/-- Two witnesses for squared distance comparison. The box
assumptions are only needed on the left. -/
theorem exists_d_sq_le_weights {b c d : g.R} (hb : 0 ≤ b)
    (hx : X.box b) (hy : Y.box b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ∃ t u, -(2*b) ≤ t ∧ t ≤ 0 ∧ -(2*b) ≤ u ∧ u ≤ 0 ∧
      c * X.d Y ^ 2 ≤ d * Z.d W ^ 2 +
        4*b * ((c * X.owe Y t - d * Z.owe W t) + (c * Y.owe X u - d * W.owe Z u)) := by
  have ha : -(2*b) ≤ 0 := by cash
  obtain ⟨t,t₁,t₂,h⟩ := exists_tail_sq_le_weights X Y Z W ha
    (hx.tail_zero hy (by cash)) hc hd
  obtain ⟨u,u₁,u₂,k⟩ := exists_tail_sq_le_weights Y X W Z ha
    (hy.tail_zero hx (by cash)) hc hd
  refine ⟨t,u,t₁,t₂,u₁,u₂,?_⟩
  have l := X.tail_sum Y 0
  have r := Z.tail_sum W 0
  simp only [neg_zero,shift_zero] at l r
  rw [← l,← r]
  linear_combination h + k

end OAI.NumberTheory.RankCircuits.Arena.Pt
