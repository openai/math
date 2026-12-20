/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.NSA.IPredSum
public import OAI.NumberTheory.RankCircuits.NSA.Extrema

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA
open IPred

variable {G : Scale} {I T : Obj} [G.Small I]
  [Testable (IPred I)] [Testable T]

/-- Empty state has cost at most zero; when all trials at state s have cost at
most b below the cap, all trials at the next state cost at most b plus
a charge (up to cap). -/
theorem fuel (L : IPred I → T → G.R) (c : I → G.R) (cap : G.R)
    (nn : ∀ i, 0 ≤ c i)
    (empty : ∀ t, L emptyP t ≤ 0)
    (step : ∀ s i, i ∉ s → ∀ b < cap, (∀ t, L s t ≤ b) →
      ∀ t, min (L (plus i s) t) cap ≤ b + c i)
    (t : T) (l : Legal L := by legal) (lc : Legal c := by legal) :
    min (L fullP t) cap ≤ Scale.sum c := by
  let : Nonempty T := ⟨t⟩
  obtain ⟨x,lx,h⟩ := l.choose_max (by legal)
  have z := ipred_le_sum (fun s => min (L s (x s)) cap) c (fun s i d => by
    cases lt_or_ge (L s (x s)) cap with
    | inl k => rw [min_eq_left k.le]; exact step s i d _ k (h s) _
    | inr k =>
        rw [min_eq_right k]
        exact (min_le_right ..).trans (le_add_of_nonneg_right (nn i)))
  exact (min_le_min_right cap (h _ t)).trans
    (z.trans (add_le_of_nonpos_left ((min_le_left ..).trans (empty _))))

/-- Exact vanishing (or nonpositive bound), allowing insertion coefficient m/(m-1). -/
theorem fuel_zero (L : IPred I → T → G.R) (m : G.R)
    (pos : 1 < m) (size : G.res (hcard I) < m - 1)
    (empty : ∀ t, L emptyP t ≤ 0)
    (step : ∀ s i, i ∉ s → ∀ b, (∀ t, L s t ≤ b) →
      ∀ t, (m - 1) * L (plus i s) t ≤ m * b)
    (t : T) (l : Legal L := by legal) :
    L fullP t ≤ 0 := by
  by_contra! k
  let d := L fullP t / (m - 1)
  have p := sub_pos.mpr pos
  have dp : 0 < d := div_pos k p
  have e : (m - 1) * d = L fullP t := mul_div_cancel₀ _ p.ne'
  have z := fuel L (fun _ => d) (L fullP t) (fun _ => dp.le) empty
    (fun s i h b r v t => min_le_of_left_le ((mul_le_mul_iff_right₀ p).mp (by
      rw [mul_add,e]
      linarith only [step s i h b v t,r]))) t
  rw [min_self,Scale.sum_const,← e] at z
  exact (mul_lt_mul_of_pos_right size dp).not_ge z

end OAI.NumberTheory.RankCircuits.NSA
