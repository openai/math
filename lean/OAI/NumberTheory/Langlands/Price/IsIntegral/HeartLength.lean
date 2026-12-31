module

public import OAI.NumberTheory.Langlands.Price.IsIntegral.IntegralHeart
public import OAI.NumberTheory.Langlands.CompleteDef
import OAI.NumberTheory.Langlands.Price.Mass
import OAI.NumberTheory.Langlands.PriceCost
import OAI.NumberTheory.Langlands.Price.HeartCost
import OAI.NumberTheory.Langlands.LengthComplete.LengthCriterion

/-! Completeness for price implies rank-metric completeness in an integral heart. -/

namespace OAI.NumberTheory.Langlands.Price.IsIntegral

open CategoryTheory Filter Topology
open scoped Ac

variable {C : TriCat.{0}} {P : Price C} (h : P.IsIntegral)
include h

private theorem stays {X : ℕ → P.heart (-1/2)} {Y : C} {c : ℕ → ℝ}
    (small : Tendsto c atTop (𝓝 0)) (le : ∀ n p, |P.r p Y - P.r p (X n).1| ≤ c n) :
    P.Ioc (-1/2) (-1/2+1) Y := by
  have van (p) (hy : ∀ n, P.r p (X n).1 = 0) : P.r p Y = 0 := by
    have : |P.r p Y| ≤ 0 := ge_of_tendsto' small fun n => by
      simpa only [hy, sub_zero] using le n p
    exact abs_eq_zero.mp (this.antisymm (abs_nonneg _))
  have ge : P.Ge 0 Y := P.ge_iff_r.mpr fun q hq => van q fun n =>
    P.ge_iff_r.mp (h.pure_iHeart _).1 q hq
  exact ⟨ge (by norm_num), P.low_iff_r.mpr fun q hq =>
    van q fun n => P.low_iff_r.mp (X n).2.2 q hq⟩

private theorem pay {X Y : P.heart (-1/2)} (f : Mor X Y) :
    letI := h.iMeasured
    P.cost f.unheart = (len _).sb f.ker + len _ f.range.quot :=
  (cost_heart f).trans (congrArg₂ _ (h.iMeasured_length _).symm (h.iMeasured_length _).symm)

private theorem drop {X Y : P.heart (-1/2)} (f : Mor X Y) :
    letI := h.iMeasured
    P.cost f.unheart = len _ X + len _ Y - ((len _).rk f + (len _).rk f) := by
  let := h.iMeasured
  rw [pay h, ← (len _).ker_add_rk f, ← (len _).sb_add_quot f.range, Length.rk]
  abel

omit h in
private theorem telescopes (L : ℕ → ℝ) (pos : ∀ n, 0 ≤ L n)
    (c : ℕ → ℝ) (nonneg : ∀ n, 0 ≤ c n) (eq : ∀ n, c n = L n - L (n+1)) :
    Summable c := by
  refine summable_of_sum_range_le (c := L 0) nonneg fun n => ?_
  simp only [eq, Finset.sum_range_sub']
  exact sub_le_self _ (pos n)

/-- A complete integral price has length-complete canonical measured heart. -/
public theorem iMeasured_complete (cp : P.Complete) :
    letI := h.iMeasured
    LengthComplete (P.heart (-1/2)) := by
  let := h.iMeasured
  apply LengthComplete.of_chains
  · intro X f hf
    have s : P.DirectSummit (fun n => (X n).1) (fun n => (f n).unheart) := by
      refine ⟨⟨_, _, fun n => (X n).2⟩, telescopes (fun n => len _ (X n))
        (fun _ => (len _).nonneg _) _ (fun n => P.cost_nonneg _) (fun n => ?_)⟩
      rw [drop h, (len _).rk_epic (hf n)]
      abel
    obtain ⟨Y, g, hg, small⟩ := cp.direct s
    let B : P.heart (-1/2) := ⟨Y, stays h (X := X) small
      (fun n p => P.abs_r_sub_le_cost p (g n))⟩
    let t n : Mor (X n) B := .heart (g n)
    exact ⟨B, t, fun n => Mor.unheart_inj (hg n), squeeze_zero
      (fun _ => (len _).sb_nonneg _)
      (fun n => (le_add_of_nonneg_right ((len _).nonneg _)).trans_eq (pay h (t n)).symm) small⟩
  · intro X f hf
    have s : P.InverseSummit (fun n => (X n).1) (fun n => (f n).unheart) := by
      refine ⟨⟨_, _, fun n => (X n).2⟩, telescopes (fun n => len _ (X n))
        (fun _ => (len _).nonneg _) _ (fun n => P.cost_nonneg _) (fun n => ?_)⟩
      rw [drop h, (len _).rk_monic (hf n)]
      abel
    obtain ⟨Y, g, hg, small⟩ := cp.inverse s
    let B : P.heart (-1/2) := ⟨Y, stays h (X := X) small
      (fun n p => by rw [abs_sub_comm]; exact P.abs_r_sub_le_cost p (g n))⟩
    let t n : Mor B (X n) := .heart (g n)
    exact ⟨B, t, fun n => Mor.unheart_inj (hg n), squeeze_zero
      (fun _ => (len _).nonneg _)
      (fun n => (le_add_of_nonneg_left ((len _).sb_nonneg _)).trans_eq (pay h (t n)).symm) small⟩

end OAI.NumberTheory.Langlands.Price.IsIntegral
