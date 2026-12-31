module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep
public import OAI.NumberTheory.Langlands.LatticeModifications.Vox
public import OAI.CategoryTheory.Langlands.ReductionTail
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.PayBasic

/-!
# Sweep Law

Statement predicate for the speed-uniform sweep. A single pose-window
cost problem has a quantile sweep solution, whose error coefficient we
can make arbitrarily small at high speeds. This file states just the
one-tuple version with fixed coefficient.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Lab

variable {Leg : Type} [Fintype Leg] {c : ClockData Leg} {h : Chassis c}
variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]

namespace LeafJob

variable (j : LeafJob h)

abbrev lab (R : RateAtlas K) := h.leafLab R j.x j.m j.l

abbrev cut (D : Vox R p C) (z : j.Route p) : D.cuts (j.lab R) :=
  D.leaf j.x z j.score

end LeafJob

namespace Rates

open CategoryTheory.Langlands

variable (D : Vox R p C) {ι : Type} [Fintype ι] (J : ι → LeafJob h) {L : Lab K}

/-- Rectangular sample coupon. -/
def strum (P : Parts L (fun i => (J i).lab R)) (z : Routes J p) : D.cuts L :=
  D.weave.weave P (fun i => (J i).cut D (z i))

/-- Window cost for the sweep (before dividing by the quantile parameter). -/
def strumFee (P : Parts L (fun i => (J i).lab R)) (W : ℝ)
    (b : Sb (win W (D.wire L))) (z : Routes J p) (s : ℝ) : ℝ :=
  gap (genTail W s (strum D J P z)) b / ∏ i, (J i).mass

/-- The one-evaluation sweep law. -/
def Swept (α c₀ ε : ℝ) : Prop :=
  ∀ (L : Lab K) (P : Parts L (fun i => (J i).lab R)) (H W : ℝ), 0 < H → H ≤ W →
    ∀ b, Sweeps J p H α c₀ ε (strumFee D J P W b)


variable {α H c₀ ε : ℝ}

lemma strumFee_scan (P : Parts L (fun i => (J i).lab R)) (hH : 0 ≤ H) (W : ℝ)
    (b : Sb (win W (D.wire L))) (z : Routes J p) :
    ScanCost H (strumFee D J P W b z) where
  H_nn := hH
  zero := by
    rw [strumFee, genTail_nonpos W le_rfl, gap_eq_zero.mpr bot_le, zero_div]
  mono := by
    intro s _ t _ hst
    refine div_le_div_of_nonneg_right (gap_mono_left ?_ _) (by positivity)
    exact spend_anti (sub_le_sub_left hst W) _

/-- Reduction to single-width sweeps. -/
lemma swept (hw : ∀ (L : Lab K) (P : Parts L (fun i => (J i).lab R)) (H : ℝ), 0 < H →
    ∀ b, Sweeps J p H α c₀ ε (strumFee D J P H b)) :
    Swept D J α c₀ ε := by
  intro L P H W hH hW b deck
  obtain ⟨w,hw⟩ := hw L P H hH ((up _ hW).pull b) deck
  refine ⟨w, fun _ => strumFee_scan D J P hH.le W b _, ?_, hw.same, hw.tiny, hw.affine, hw.motion⟩
  intro x z hx
  have eq : Set.EqOn (strumFee D J P W b z)
      (strumFee D J P H ((up _ hW).pull b) z) (Set.Icc 0 H) := by
    intro s hs
    rw [strumFee,strumFee,← Mor.gap_gc, genTail_up hs.2]
  rw [ScanCost.scan_congr eq]
  exact hw.estimate hx

end Rates
end OAI.NumberTheory.Langlands.LatticeModifications
