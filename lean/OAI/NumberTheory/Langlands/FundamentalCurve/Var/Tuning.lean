module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Chimed
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Dialtone.Hum
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.House.Tested

/-!
# Center calibration
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {m n : Machine D.P} {E F : N}

variable {w w' : Ctx Noise} {V : Voice D} {g : Gallery D}
variable {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [LengthComplete C]

open scoped Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Matching Ranked Filter Topology
variable {ι : Type}

variable [SurfaceTheorem] [HeraldTheorem]

namespace Dialtone
variable (R : Dialtone g)

lemma pair_rank (x y : Noise) :
    rk (R.pair x y) =
      D.success (.pair x y) (center M (Badge.twins x y)) := by
  rw [pair,Pack.rk_read _ (R.sees _) (D.formula_pattern _),
    D.pattern_mass _ (Book.legal _) (by rw [g.X_star]; exact pd_one_center ..),g.X_star]

lemma pair_odds :
    ∃ c > 0, ∀ x y, rk (R.pair x y) = c * Matching.det x y ^ M.a := by
  obtain ⟨b,p,h⟩ := yield_pair M
  refine ⟨D.B.scale ^ Fintype.card (Unit ⊕ Unit) * b,
    mul_pos (pow_pos D.badge.pos _) p, fun x y => ?_⟩
  rw [pair_rank, Arc.success,h, ← mul_assoc]

end Dialtone

namespace House

variable {H : House g V C} (b : H.Built)
variable {r : Roster w E ι} {s : Finset ι}
variable [TensorMeasured C]

namespace Built
include b

lemma sector_level (r : Roster w E ι) (i : ι) :
    rk (H.theater.sector r i) = D.level r i (center M w) := by
  rw [← b.sectorRecipe, ← Arc.runner_one,
    (H.hall w E).rk_view _ (D.anchored_runner (r.apart_one i)).formula,
    D.runner_mass (r.apart_one i) (Book.legal _)
      (fun _ _ => by rw [g.X_star]; exact pd_one_center ..),
    g.X_star,Finset.sum_singleton]

open scoped NNReal
variable [PriceTheorem]

lemma sector_chime (a : r.Apart s) {x d} (hd : (H.hall w E).Hire x d) :
    Chimed d (s.sup (H.theater.sector r)) s
      (fun j => D.level r j (center M w))
      (fun j => M.eval ((r.mat j).mean M) (M.square x)) := by
  rw [← b.runnerRecipe a]
  have pd (j) (_ : j ∈ s) := pd_one_center M (r.mat j)
  have leg := (g.star w).legal
  rw [g.X_star] at leg
  apply Chimed.ofHigh
  · rw [(H.hall w E).rk_view _ (D.anchored_runner a).formula,
      g.X_star, D.runner_mass a leg pd]
  intro t
  obtain ⟨R,h,_⟩ := Voice.Audible.quote_exists leg (M.col x)
  have tnd : Tendsto (fun k : ℝ≥0 => (k:ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  filter_upwards [tnd.eventually (eventually_ge_atTop (t+M.rent R)),
    tnd.eventually (eventually_gt_atTop 0)] with k hk kp
  have e := hd.price (g.star w) t [((k:ℝ).toNNReal,D.runner r s)]
    (by simpa [CutTilt.Uses] using (D.anchored_runner a).formula)
  rw [g.aim_star,g.X_star,M.eye_mul,
    b.resident.toAudible.runner_price a pd h t kp hk,Real.toNNReal_coe] at e
  refine e.trans ?_
  simp only [Arc.bill,price_center]

lemma tested : H.Tested H.pair where
  plain r i := ⟨_, _, _, D.formula_flag r i, b.sectorRecipe r i⟩
  herm p := by rw [← price_center]; exact hermitian_price (pd_one_center ..)
  test r i _ _ hd := by
    have h := b.sector_chime (r.apart_one i) hd
    rw [Finset.sup_singleton] at h
    exact h.single

lemma oracle [GrowthTheorem]
    (vary : ∀ z, 0 < z → ∃ E : N, len N E = z) :
    ∃ O : AlignCal.Oracle H.theater, O.Valid := by
  obtain ⟨R⟩ := Dialtone.exists g vary
  exact ⟨R.oracle H,R.valid b R.pair_odds⟩

end Built
end House
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
