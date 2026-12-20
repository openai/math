/- Changed for OAI.NumberTheory.EllipticRank: sparse legality port. -/
module
public import OAI.NumberTheory.RankCircuits.Dynamo.Voice
public import OAI.NumberTheory.RankCircuits.Dynamo.Surplus

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo.Zoom
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

theorem back (k : ℕˢ) : k = 0 ∨ ∃ d, k = d + 1 := by
  standardize; cases k
  · exact Or.inl rfl
  · exact Or.inr ⟨_,rfl⟩

@[internal] def width (d : ℕˢ) : ℕˢ := 2^d

theorem width_zero : width 0 = 1 := by standardize; simp
theorem width_succ (d) : width (d+1) = width d + width d := by
  standardize; push_cast; rw [pow_succ',two_mul]

theorem width_bounds {i d} (h : d ≤ height i) :
    1 ≤ width d ∧ width d ≤ len i := by
  change 1 ≤ width d ∧ width d ≤ width (height i)
  standardize with h
  exact ⟨Nat.one_le_pow _ _ (by decide), Nat.pow_le_pow_right (by decide) h⟩

/-- If a legal score is subadditive under joining halves, then
nonpositivity on leaves suffices. Demonstrated with an extra factor
shrinking the score in passage to a higher node. -/
theorem dyad_nonpos (i : ℕˢ) (f : ℕˢ → ℕˢ → 𝕜) (lf : Legal f)
    (base : ∀ r, r < len i → f 0 r ≤ 0)
    (step : ∀ d, d < height i → ∀ r, f (d+1) r ≤ f d r + f d (r + width d)) :
    f (height i) 0 ≤ 0 := by
  suffices ∀ d r, (d ≤ height i ∧ r + width d ≤ len i) →
      rn (width (height i - d))^2 * f d r ≤ 0 by
    have q := this (height i) 0 ⟨le_rfl,by rw [zero_add]; exact le_rfl⟩
    rw [tsub_self,width_zero] at q
    xrtrop +cash
  refine surplus2 _ _ _ (by legal) (by legal) (by legal) ?_ ?_
  · refine codeMask _ _ _ ?_ (encodeTest _)
    code_via [encodeNat (fun x => ifst x) (height i) (by xtrop +cash),
      encodeNat (fun x => isnd x) (len i) (by xtrop +cash)]
    intro x y a b l k
    rw [a l.1 k.1, b ((le_self_add ..).trans l.2) ((le_self_add ..).trans k.2)]
  intro M p b k r
  rintro ⟨le,hr⟩
  rcases back k with rfl|⟨d,rfl⟩
  · rw [width_zero] at hr
    cash [base r (by xrtrop +cash)]
  rw [width_succ] at hr
  have l := b d r (by xrtrop +cash)
  have g := b d (r + width d) (by xrtrop +cash)
  have eq : rn (width (height i - d)) = 2*rn (width (height i - (d+1))) := by
    have w : height i - d = (height i - (d+1))+1 := by xrtrop +cash
    rw [w,width_succ]
    xrtrop +cash only [width_bounds (show height i - (d+1) ≤ height i by xrtrop +cash)]
  rw [eq] at l g
  cash [step d (by xrtrop +cash) r]

theorem dyad (i : ℕˢ) (f : ℕˢ → ℕˢ → 𝕜) (lf : Legal f)
    (step : ∀ d, d < height i → ∀ r, 2*f (d+1) r ≤ f d r + f d (r + width d))
    (F : ℕˢ → 𝕜) (lF : Legal F) (C)
    (base : ∀ r, r < len i → f 0 r + (F (r+1)-F r) ≤ C) :
    F (len i) - F 0 ≤ rn (len i) * (C - f (height i) 0) := by
  suffices F (0 + width (height i)) - F 0 -
      rn (width (height i)) * (C - f (height i) 0) ≤ 0 by
    rw [zero_add] at this; exact sub_nonpos.mp this
  apply dyad_nonpos i (fun d r =>
    F (r + width d) - F r - rn (width d) * (C - f d r))
  · legal
  · intro r k
    rw [width_zero, show rn 1 = 1 by xrtrop +cash]
    cash [base r k]
  intro d k r
  rw [width_succ,← add_assoc]
  have w := width_bounds k.le
  have p : 0 ≤ rn (width d) := by xrtrop +cash
  rw [show rn (width d + width d) = 2*rn (width d) by xrtrop +cash]
  cash [step d k r]

theorem dyad_le (i : ℕˢ) (f : ℕˢ → ℕˢ → 𝕜) (lf : Legal f)
    (step : ∀ d, d < height i → ∀ r, 2*f (d+1) r ≤ f d r + f d (r + width d))
    (C) (base : ∀ r, r < len i → f 0 r ≤ C) :
    f (height i) 0 ≤ C := by
  have q := dyad i f lf step (fun _ => 0) (by legal) C
    (fun r h => by cash [base r h])
  cash [show 0 < rn (len i) by xrtrop +cash]

end OAI.NumberTheory.RankCircuits.Dynamo.Zoom
