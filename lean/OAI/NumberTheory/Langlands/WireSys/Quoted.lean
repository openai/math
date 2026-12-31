module

public import OAI.NumberTheory.Langlands.WireSys.Tariff
public import OAI.Optimization.Langlands.Fee.Play

/-!
# Quoting

Auction winners for objectives at one scale can quote fees at a
coarser scale. This is an abstract package for two arguments in
the P2 cocycle continuation:
* mixed-edge recurrence needs only winning at strike one half;
* to show lifting of winners, exploit stability while varying strike.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WireSys

open Filter Topology

variable {C : Ac} [Tensor C]

/-- `win t x r`: a cut optimizing in response to target x at strike r,
at scale t. We only use strikes between 0 (exclusive) and 1 (inclusive). -/
structure Quoted (S : WireSys C) extends S.Tariff where
  win : ℝ → {X : C} → S.pred X → ℝ → S.pred X
  strategy (t) {X} (x : S.pred X) : (fees t).fee.Strategy x (win t x)
  win_lcyl (t) (Y : C) {X} (x : S.pred X) {r : ℝ} (hr : r ∈ Set.Ioc 0 1) :
    win t (S.ten.lcyl Y x) r = S.ten.lcyl Y (win t x r)
  quote (t) {X} (x : S.pred X) :
    (fees t).fee x =
      2 * (fees (t + Real.log 2)).fee.pay (1/2) x (win (t + Real.log 2) x (1/2))
  win_bound (t s) {X} (x : S.pred X) :
    (fees s).fee (win (t + Real.log 2) x (1/2)) ≤
      Real.exp (t - s) * (fees t).fee x

namespace Quoted

open Optimization.Langlands

variable {S : WireSys C} (P : S.Quoted) {X : C}

lemma dist_win_le (t) (x : S.pred X) :
    dist x (P.win (t + Real.log 2) x (1/2)) ≤ (P.fees t).fee x := by
  rw [dist_eq_rdist, P.quote t x, Fee.pay_half]
  exact le_add_of_nonneg_left (mul_nonneg zero_le_two ((P.fees _).fee.nonneg _))

lemma tendsto_win (x : S.pred X) :
    Tendsto (fun t ↦ P.win (t + Real.log 2) x (1/2)) atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun t ↦ ?_) (P.decay x)
  simpa only [dist_comm] using P.dist_win_le t x

/-- Rank matching of winners across strikes implies fee matching. -/
lemma eq_of_rk {T : WireSys C} (Q : T.Quoted)
    {x : S.pred X} {y : T.pred X} (e : rk x = rk y)
    (t s : ℝ)
    (he : ∀ r ∈ Set.Ioc (0:ℝ) 1,
      rk (P.win (t + Real.log 2) x r) = rk (Q.win (s + Real.log 2) y r)) :
    (P.fees t).fee x = (Q.fees s).fee y := by
  rw [P.quote, Q.quote, (P.strategy ..).eq (Q.strategy ..) e he]
  exact ⟨one_half_pos, (half_lt_self one_pos).le⟩

end Quoted
end OAI.NumberTheory.Langlands.WireSys
