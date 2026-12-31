module

public import OAI.NumberTheory.Langlands.LatticeModifications.CampusCapsule
public import OAI.CategoryTheory.Langlands.ReductionTail
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Scan

/-!
# Raw quantile in a capsule

Cost is in window units at the raw sample mass. Scan height `H` may
be shorter than the observation window `W`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Capsule

open CategoryTheory.Langlands
open scoped Ac
set_option autoImplicit false

variable [GenericKit.{0}]
  {I : Type*} {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {sites : I → Type*}
  (c : Capsule C sites)

def rainCost (i : I) (W : ℝ) (T : Sb (win W (c.bundle i))) (x : sites i) (s : ℝ) : ℝ :=
  gap (genTail W s (c.cut i x)) T / c.mass i

def scan (i : I) (W H α : ℝ) (T : Sb (win W (c.bundle i))) (x : sites i) : ℝ :=
  Rates.scan H α (c.rainCost i W T x)

variable {i : I} {W H α : ℝ}

lemma rainCost_spec (hH : 0 ≤ H) (hW : H ≤ W)
    (T : Sb (win W (c.bundle i))) (x : sites i) : Rates.ScanCost H (c.rainCost i W T x) where
  H_nn := hH
  zero := by rw [rainCost, genTail_nonpos W le_rfl, gap_eq_zero.mpr bot_le, zero_div]
  mono := by
    intro s _ t ht h
    apply div_le_div_of_nonneg_right _ (c.mass_pos i).le
    apply gap_mono_left
    rw [← sub_sub_cancel t s, ← lower_genTail (ht.2.trans hW) (sub_nonneg.mpr h)]
    apply push_tau_le

variable {T T' : Sb (win W (c.bundle i))} {x : sites i}

lemma scan_mem (hH : 0 ≤ H) (hW : H ≤ W) (ha : 0 < α) :
    c.scan i W H α T x ∈ Set.Icc 0 H :=
  (c.rainCost_spec hH hW T x).mem ha

lemma scan_lower (hH : 0 ≤ H) (hW : H ≤ W) (ha : 0 < α) {s : ℝ} (hs : s ∈ Set.Icc 0 H) :
    s - c.rainCost i W T x s / α ≤ c.scan i W H α T x :=
  (c.rainCost_spec hH hW T x).lower ha hs

lemma scan_test (hH : 0 ≤ H) (hW : H ≤ W) (ha : 0 < α) {s : ℝ} (h₀ : 0 ≤ s)
    (hs : s < c.scan i W H α T x) : c.rainCost i W T x s ≤ H * α :=
  (c.rainCost_spec hH hW T x).test ha h₀ hs

lemma scan_mono (hH : 0 ≤ H) (hW : H ≤ W) (ha : 0 < α) (ht : T ≤ T') :
    c.scan i W H α T x ≤ c.scan i W H α T' x := by
  apply Rates.scanOn_le hH
  intro s hs
  refine le_trans (sub_le_sub_left ?_ _) (c.scan_lower hH hW ha hs)
  exact div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (gap_anti_right ht _) (c.mass_pos i).le) ha.le

end OAI.NumberTheory.Langlands.LatticeModifications.Capsule
