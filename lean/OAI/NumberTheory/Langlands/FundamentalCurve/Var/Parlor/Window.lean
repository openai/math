module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Parlor.Quotes

/-!
# Balance window: estimate loss by any seen target
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Ranked
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {V : Voice D}
variable {m d : Machine D.P} {E G : N} {A : Shape}
variable {T U : Rule m E} {X : M.Sq m.A.pos}
variable {J : Shape} {δ q H : ℝ} {n : ℕ} {F : M.Rect m.A.pos J.pos}
open Voice
namespace Parlor
open Arc Filter Topology
variable {R ε μ : ℝ}

variable {ι κ : Type} [Fintype ι] [Fintype κ] {g : Gallery D}
variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
variable {P : Parlor g V ι E L} {α : L}

/-- Slope forecast from two observations lo and hi. -/
def forecast (J : Shape) (δ H r lo hi : ℝ) :=
  (lo + ceilingFee J H * (hi-lo)) / (1 - Fintype.card J.pos * (δ*r))

lemma fee_one (J : Shape) (p : 0 ≤ H) : 1 ≤ ceilingFee J H :=
  Real.one_le_exp_iff.mpr (by positivity)

variable {x : M.Rect ι J.pos} {r : ℝ}

lemma Acc.cost {b lo hi}
    (p : 0 < 1 - Fintype.card J.pos * (δ*r))
    (h : Acc (ceilingFee J H) (δ*r) (Fintype.card J.pos) b (δ*lo) (δ*hi)) :
    b ≤ δ * forecast J δ H r lo hi := by
  rw [forecast, ← mul_div_assoc, le_div_iff₀ p]
  linarith only [h.2.2]

variable [SurfaceTheorem] [PriceTheorem]

private lemma cost_plain
    (v : V.Regulated) (c : V.Coil J δ n)
    (pr : 0 ≤ r) (small : δ*r ≤ H)
    (safe : 0 < 1 - Fintype.card J.pos * (δ*r))
    (big : H ≤ n)
    (b : V.Stamp q (1+H/n))
    (B : Book g ι m)
    (h : c.Roomy m B.X (B.aim*x) q)
    (ht : D.Formula T) (hu : D.Formula U) :
    -c.balance b B.X (B.aim*x) T ≤
      δ * forecast J δ H r (P.charge x r r (P.view B U))
        (P.charge x (n/δ) (H/δ) (P.view B U)) - rk (P.view B U) +
        gap (P.view B U) (P.view B T) * ceilingFee J H := by
  rw [← charge_eq B hu,← charge_eq B hu,P.rk_view B hu,← gap_view B hu ht]
  have k := Acc.cost safe (c.acc b v h hu pr small big)
  have z := c.le_balance b h hu ht ((mul_nonneg c.hδ.le pr).trans small)
  linarith only [k,z]

variable [MetricSpace L] [RankMetric L]

/-- Uniformly in **large diagonal** after n has been chosen. -/
lemma seen_window {K : ℝ} (v : V.Regulated) (c : V.Coil J δ n)
    (pr : 0 ≤ r) (small : δ*r ≤ H)
    (safe : 0 < 1 - Fintype.card J.pos * (δ*r))
    (big : H ≤ n)
    (B : Book g ι m) (ht : D.Formula T)
    (seen : P.Seen α) (quo : P.Quoted x α K)
    {target : ℝ}
    (window : δ * forecast J δ H r (P.charge x r r α) K - rk α +
      gap α (P.view B T) * ceilingFee J H < target) :
    ∀ᶠ q in atTop, ∀ b : V.Stamp q (1+H/n),
      -c.balance b B.X (B.aim*x) T < target := by
  have pδ := c.hδ
  have pH := (mul_nonneg pδ.le pr).trans small
  let f (β : L) := δ * forecast J δ H r (P.charge x r r β)
    (P.charge x (n/δ) (H/δ) β) - rk β + gap β (P.view B T) * ceilingFee J H
  have cf : Continuous f :=
    ((continuous_const.mul (((cont_charge x pr pr).add (continuous_const.mul
      ((cont_charge x (by positivity) (by positivity)).sub (cont_charge x pr pr)))).div_const
      _)).sub continuous_rk).add ((const_gap _).mul continuous_const)
  have h : f α < target := by
    refine lt_of_le_of_lt ?_ window
    unfold f forecast
    have := zero_le_one.trans (fee_one J pH)
    gcongr
    exact quo.cap (by positivity) (by positivity)
  obtain ⟨d,B',i,hi,U,hu,hf⟩ := seen.more B
    (show ∀ᶠ β in 𝓝 α, f β < target from cf.continuousAt.eventually (gt_mem_nhds h))
  filter_upwards [c.fits B'.legal (B'.aim*x)] with q room
  intro b
  have a := cost_plain (P := P) v c pr small safe big b B' room (ht.extend i) hu
  rw [P.extend hi, c.extend b hi.free room ht, hi.X,hi.link] at a
  exact a.trans_lt hf

end Parlor
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
