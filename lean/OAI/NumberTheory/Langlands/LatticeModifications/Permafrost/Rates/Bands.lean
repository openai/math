module

public import OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Lead

import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Width

/-! # Numerical reach and mixed wages -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.Permafrost

open Wall Supply
variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {g : Rise l Unit}


variable (r : Rates g) (F : Face) (x : Col → ℚ)

lemma Rates.reach_sum : r.reach F x =
    S.clock.span (∑ i ∈ F, (x i : ℝ) • S.clock.len (r.colors i)) := by
  rw [← Finset.sum_attach, reach, span, LinearMap.comp_apply]
  congr 1; ext j; rw [Finset.sum_apply]; rfl

lemma Rates.reach_add (y) : r.reach F (x + y) = r.reach F x + r.reach F y := by
  unfold reach
  rw [← map_add]
  congr 1; ext; simp

lemma Rates.reach_joint {G H : Face} (g : G ⊆ F) (h : H ⊆ F) {x y : Col → ℚ}
    (hx : G.supports x) (hy : H.supports y) :
    r.reach F (x+y) = r.reach G x + r.reach H y := by
  rw [reach_add, reach_sum, reach_sum, reach_sum, reach_sum,
    Finset.sum_subset g (by intros; simp [hx _ (by assumption)]),
    Finset.sum_subset h (by intros; simp [hy _ (by assumption)])]

lemma Rates.reach_smul (a : ℚ) : r.reach F (a • x) = (a : ℝ) • r.reach F x := by
  unfold reach
  rw [← map_smul]
  congr 1; ext; simp

variable (s : Schedule S.clock) (hs : s.color = r.colors)
include hs

lemma Rates.reach_paint :
    S.clock.span (S.clock.bleed (s.paint F (fun i => x i))) = r.reach F x := by
  rw [Schedule.paint, ClockData.bleed_tint, hs]; rfl

lemma Rates.cloth_reach :
    g.cloth (s.paint F (fun i => x i)) = Rates.arrange g (r.reach F x) := by
  ext i
  rw [Rise.cloth_apply, r.reach_paint F x s hs]; rfl

lemma Rates.unary_reach :
    r.unary (r.reach F x) =
      r.σ * S.clock.lenRR 0 (S.clock.bleed (s.paint F (fun i => x i))) := by
  rw [ClockData.lenRR_real, r.reach_paint F x s hs, ClockData.vol_zero, div_one]; rfl

lemma Rates.drip_reach (t z : ℝ) :
    r.drip t (r.reach F x) z = r.σ *
      (t * r.weave.form.vol (g.cloth (s.paint F (fun i => x i)), z)) := by
  rw [r.cloth_reach F x s hs]; rfl

omit hs
lemma Rates.debit_eq (tags : g.Tags) (t : ℝ) (w : Width S) (z : ℝ) :
    r.debit t w z = r.σ ^ 2 *
      Ribbon.debit (q := g.solo tags) (b := g.neutral () false) r.weave t r.speed 1 w z := rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Permafrost
