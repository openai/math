module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Concentration.Regime
public import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.GrowthBudget

/-!
# Carrying the budget cap through dilation and offset

Supplement for lexical readings of coefficient estimates, *Arithmetic estimates* endgames
H and K; adapter. Interface; like existing budget rules.
Building on Concentration, CompatibleLocalPrices, LocalEstimates.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.Concentration

open Puiseux

variable {J K : Type} [Field K] [NumberField K] {e : J → ℕ+}
variable {d : Level} {N X L A : ℝ} {S : J → ℝ} {s : GrowthBudget K e}

structure CapRules (d : Level) (N X L A : ℝ) (S : J → ℝ) (s : GrowthBudget K e) : Prop where
  puff (c : ℝ) : Cap d N X L (A + max c 0) e S (s.puff c)
  dilate (hN : 0 ≤ N) {n : ℕ} (hn : 1 ≤ n) :
    Cap d (N*n) X L (A*n) e S (s.dilate n)
  adjust {N' X' L' A' : ℝ}
    (hN : N ≤ N') (hL : L' ≤ L) (hA : A ≤ A') (hX : N*X ≤ N'*X') :
    Cap d N' X' L' A' e S s

class Staff : Prop where
  rules {J K : Type} [Field K] [NumberField K] {e : J → ℕ+}
    {d : Level} {N X L A : ℝ} {S : J → ℝ} {s : GrowthBudget K e} :
    Cap d N X L A e S s → CapRules d N X L A S s

variable [Staff]

theorem Cap.puff (h : Cap d N X L A e S s) (c : ℝ) :
    Cap d N X L (A + max c 0) e S (s.puff c) :=
  (Staff.rules h).puff c

theorem Cap.dilate (h : Cap d N X L A e S s) (hN : 0 ≤ N) {n : ℕ} (hn : 1 ≤ n) :
    Cap d (N*n) X L (A*n) e S (s.dilate n) :=
  (Staff.rules h).dilate hN hn

theorem Cap.adjust (h : Cap d N X L A e S s) {N' X' L' A' : ℝ}
    (hN : N ≤ N') (hL : L' ≤ L) (hA : A ≤ A') (hX : N*X ≤ N'*X') :
    Cap d N' X' L' A' e S s :=
  (Staff.rules h).adjust hN hL hA hX

theorem Cap.mono (h : Cap d N X L A e S s) (hX : 0 ≤ X) {N' : ℝ} (hN : N ≤ N') :
    Cap d N' X L A e S s :=
  h.adjust hN le_rfl le_rfl (mul_le_mul_of_nonneg_right hN hX)

end OAI.NumberTheory.Transcendence.VolumeComparison.Concentration
