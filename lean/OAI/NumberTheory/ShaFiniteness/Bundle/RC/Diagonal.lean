module
public import OAI.NumberTheory.RankCircuits.Rich.Wealth

import OAI.NumberTheory.RankCircuits.Rich.Supply
import OAI.NumberTheory.RankCircuits.NSA.Saturation

/-!
# Saturation of closed standard-part conditions on cuts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.RC
open OAI.NumberTheory.RankCircuits NSA Growth HX
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : Sig G} {C : HX G κ}

private theorem array [C.FullStock] (X : C.Obj) (u : ℕ → X.Sub) :
    ∃ b : HFin horizonN → X.Sub, Legal b ∧ ∀ n, ∃ i, b i = u n := by
  have point (n : ℕ) : ∃ i : HFin horizonN, hval i = std n := by
    have h := horizonN_gt n
    standardize with h
    exact ⟨⟨_, h⟩, rfl⟩
  obtain ⟨i, _⟩ := point 0
  obtain ⟨r⟩ := stocked_sub (fun _ : HFin horizonN => X)
  choose a ha using fun n => r.surj i (u n)
  obtain ⟨g, hg⟩ := extend_seq a
  have hl := r.legal_get
  refine ⟨fun j => r.get i (g (hval j)), by legal, fun n => ?_⟩
  obtain ⟨j, h⟩ := point n
  exact ⟨j, by dsimp only; rw [h, hg, ha]⟩

private theorem signs (x : ℝˢ) : x ≤ₐ[2] 0 ↔
    ∀ n : ℕ, 2^n * max x 0 < 1 := by
  simp [AlmostLE, Much, Grow, abs_of_nonneg (le_max_right x 0)]

/-- Countably many standard-part upper bounds of legal observables on cuts
can be met if they can be met finitely. -/
theorem diagonal [C.FullStock] (X : C.Obj) (f : ℕ → X.Sub → G.R)
    (hf : ∀ n, Legal (f n))
    (h : ∀ n, ∃ U, ∀ i ≤ n, f i U ≤ₐ[2] 0) :
    ∃ U, ∀ i, f i U ≤ₐ[2] 0 := by
  choose u hu using h
  obtain ⟨b, hb, beta⟩ := array X u
  choose g hg using fun i =>
    (show Legal (fun j => f i (b j)) by legal).approxRes
  have comp i j : f i (b j) ≤ₐ[2] 0 ↔ g i j ≤ₐ[2] 0 := by
    rtrop only [hg i j]
  obtain ⟨j, hj⟩ := saturation (fun n j =>
      2 ^ n.unpair.2 * max (g n.unpair.1 j) 0 < 1)
    (fun n => by legal)
    (fun n => by
      obtain ⟨j, hj⟩ := beta n
      exact ⟨j, fun k hkn => (signs _).mp ((comp _ _).mp
        (by rw [hj]; exact hu n _ ((Nat.unpair_left_le k).trans hkn))) _⟩)
  exact ⟨b j, fun i => (comp _ _).mpr ((signs _).mpr (fun n => by
    simpa using hj (i.pair n)))⟩

end OAI.NumberTheory.ShaFiniteness.RC
