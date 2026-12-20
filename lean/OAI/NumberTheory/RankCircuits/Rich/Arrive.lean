module
public import OAI.NumberTheory.RankCircuits.NSA.Range

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

set_option autoImplicit false

open Growth
variable {g : Scale}

/-- Strict descent above a threshold forces arrival. -/
theorem Legal.arrive {f : ℕˢ → g.R} (l : Legal f) (c : g.R)
    (h : ∀ n, c < f (n+1) → f (n+1) < f n) :
    f horizonN ≤ c := by
  let s (n : ℕˢ) : ℝˢ := min 1 (n/horizonH)
  have b := horizonN_gt 0
  have e : (horizonN : ℝˢ) = horizonH := rfl
  have bd (n) : 0 ≤ s n ∧ s n ≤ 1 := by
    unfold s horizonH; standardize; exact ⟨by positivity,min_le_left ..⟩
  let a (n) := g.res' (s n) (by rtrop only [bd n])
  have z : a 0 = 0 := by
    rw [show a 0 = g.res (s 0) from rfl, show s 0 = 0 by unfold s; standardize; simp]
    simp
  have w : a horizonN = 1 := by
    rw [show a horizonN = g.res (s horizonN) from rfl, show s horizonN = 1 by
      unfold s horizonH; standardize with b; rw [div_self (by positivity), min_self]]
    simp
  have adj (n) : a (n+1) = a n := by
    have d : |s (n+1)-s n| ≤ horizonH⁻¹ := by
      unfold s horizonH; standardize; push_cast; rw [add_div, one_div]
      suffices ∀ x y : ℝ, 0 ≤ y → |min 1 (x+y)-min 1 x| ≤ y by exact this _ _ (by positivity)
      grind
    unfold a Scale.res'; rtrop only [d,bd n,g.below]

  have k : Legal (fun n => a n * (f n-c)) := by unfold a s; legal
  obtain ⟨i,hi,m⟩ := k.maxNat (n:=horizonN) (by rw [e]; trop)
  by_contra! h'
  have pos : 0 < a i * (f i-c) :=
    lt_of_lt_of_le (by rw [w,one_mul]; exact sub_pos.mpr h') (m horizonN le_rfl)
  have : i ≠ 0 := fun e => by rw [e,z,zero_mul] at pos; exact (lt_irrefl _ pos)
  obtain ⟨n,rfl⟩ : ∃ n, i = n+1 := by standardize with this; exact ⟨i-1, by omega⟩
  have r : 0 ≤ a (n+1) := by unfold a Scale.res'; rtrop only [bd (n+1)]
  rcases mul_pos_iff.mp pos with ⟨p,q⟩|⟨p,_⟩
  · refine not_lt_of_ge (m n (by standardize with hi; omega)) ?_
    rw [← adj n]
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right (h _ (sub_pos.mp q)) _) p
  · exact not_lt_of_ge r p

end OAI.NumberTheory.RankCircuits.NSA
