/- Changed for OAI.NumberTheory.EllipticRank: sparse legality port. -/
module
public import OAI.NumberTheory.RankCircuits.Dynamo.Drift

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo.Zoom
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

variable {K : ℕˢ}

theorem parabola (s : K ≤ spanMax) (f : ℕˢ → 𝕜) (l : Legal f) {ε} (p : 0 ≤ ε)
    (left : f 0 ≤ 0) (right : f K ≤ 0)
    (step : ∀ j, 1 ≤ j → j < K →
      f j ≤ (1-leanR)*f (j-1) + leanR*f (j+1) + ε)
    (i) (hi : i ≤ K) :
    f i ≤ (rn K)^2 * ε := by
  classical
  let g j := if j ≤ K then f j else 0
  let b j := if j ≤ K then rn K ^ 2 - (rn K - rn j)^2 else 0
  have coord j (a : j ≤ K) : 0 ≤ rn j ∧ rn j ≤ rn K := by xrtrop +cash
  have bound j : 0 ≤ b j ∧ b j ≤ rn K ^ 2 := by
    unfold b; split
    · xtrop [coord j ‹_›]
    xtrop
  suffices g i ≤ b i * ε from by rw [show g i = f i from ite_eq_left hi] at this; xtrop [bound i]
  have := Scale.small_hFin (show topS.Mod (↑(K+1)) by xtrop +cash)
  have := Scale.Small.testable topS (HFin (K+1))
  have fin j (hj : j ≤ K) : ∃ x : HFin (K+1), hval x = j := by
    standardize with hj; exact ⟨⟨_,by omega⟩,rfl⟩
  obtain ⟨_,rfl⟩ := fin i hi
  apply absorb (fun x => g (hval x)) (fun x => b (hval x)) (by unfold g; legal) (by unfold b; legal) ε _ p
  intro y
  generalize eq : hval y = j
  have nn := (bound j).1
  refine ⟨nn, ?_⟩
  by_cases a : j ≤ K
  swap
  · left; rw [show g j = 0 from ite_eq_right a]; cash
  by_cases e : j = 0 ∨ j = K
  · left; rw [show g j = f j from ite_eq_left a]; rcases e with rfl|rfl <;> cash

  right
  have l1 : 1 ≤ j := by xrtrop +cash
  have lt : j < K := by xrtrop +cash
  have m : j-1 ≤ K := by xrtrop +cash
  have n : j+1 ≤ K := by xrtrop +cash
  obtain ⟨x,u⟩ := fin _ m
  obtain ⟨z,v⟩ := fin _ n
  refine ⟨weights,triple x z y,?_,?_⟩
  · simp only [weights_E,b,triple,u,v,ite_eq_left m,ite_eq_left n,ite_eq_left a]
    rw [show rn (j-1) = rn j - 1 by xrtrop +cash,
        show rn (j+1) = rn j + 1 by xrtrop +cash]
    xtrop only [coord j a]
  simpa [weights_E,g,u,v,eq,m,n,a] using step j l1 lt

/-- Interpolation against any slope. -/
theorem linear (s : K ≤ spanMax) (f : ℕˢ → 𝕜) (l : Legal f)
    (step : ∀ j, 1 ≤ j → j < K →
      f j ≤ (1-leanR)*f (j-1) + leanR*f (j+1))
    {A v} (left : f 0 ≤ A) (right : f K ≤ A + v * rn K)
    (i) (hi : i ≤ K) :
    f i ≤ A + v * rn i + (rn K)^2 * (|v| * drift) := by
  have p := drift_bounds.1
  have z := parabola s (fun j => f j - (A + v * rn j)) (by legal)
    (show 0 ≤ |v| * drift by cash)
    (by rw [show rn 0 = 0 by xrtrop +cash]; cash) (by cash)
    (by
      intro j a b
      rw [show rn (j-1) = rn j - 1 by xrtrop +cash,
          show rn (j+1) = rn j + 1 by xrtrop +cash]
      xtrop [step j a b]) i hi
  xtrop

end OAI.NumberTheory.RankCircuits.Dynamo.Zoom
