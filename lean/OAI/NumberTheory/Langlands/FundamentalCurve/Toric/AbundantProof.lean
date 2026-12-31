module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Abundant
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Sample
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Passive.PassiveReturn
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Passive.PassiveBr
public import OAI.NumberTheory.Langlands.BaseAmbient

/-!
# Abundance proof
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith OC _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Comp Amp Filter

private lemma desk [AxesAPI] [LandingAPI] [PricesAPI]
    (D : Desk) (w : ℝ) (hw : D.W / xi ≤ w) :
    ∃ U, Admissible (D.H w) D.S D.p D.R D.c U := by
  obtain ⟨p⟩ := PricesAPI.get D
  have pos := div_pos (zero_lt_one.trans_le D.W_ge) xi_pos
  exact ⟨_, (p.common (pos.trans_le hw) ((div_le_iff₀' xi_pos).mp hw)).2.1⟩

variable [AxesAPI] [HaveCanSpec] [TwistAPI]

private lemma pad {B : Base} [B.Valid] {s} {r : Realization s B}
    {G : Type} [Finite G] {S : SectorRay B G} {p R c W w₀ M}
    (h : ReturnsLarge (axes r) S p R c W w₀ M)
    (hw : 0 ≤ w₀) (ok : S.Good) (un : GaugeUnique B)
    (P : B.R.Bundle) (hp : P.Neutral) (hr : P.rank = 1) :
    ReturnsLarge ((axes r).pad P) S p R c W w₀ M where
  first := by
    obtain ⟨U, hf⟩ := h.first
    exact ⟨_, Passive.back P un hp hr (AxesAPI.law r (by positivity)) ok hf⟩
  large w le := by
    obtain ⟨U, hf⟩ := h.large w le
    refine ⟨_, Passive.back P un hp hr (AxesAPI.law r (hw.trans le)) ok hf.toBack, ?_⟩
    exact hf.rank.trans_eq (Passive.rank_pad P _ hr).symm

theorem abundantProof [LandingAPI] [PricesAPI]
    (un : ∀ B : Base, [B.Valid] → GaugeUnique B) : Abundance := by
  -- As in `extractProof`, make a Desk. Here keep track of a fixed width
  -- threshold, while allowing M to tend to infinity.
  intro B _ s r G _ _ S σ good away ret
  obtain ⟨W, hW, back⟩ := ret eta eta_pos (by norm_num [eta, xi, beta])
  refine ⟨W, hW, W / xi, ?_⟩
  have far : ∀ᶠ M : ℝ in atTop, ∀ (i j : G), i ≠ j →
      2 * (Nat.card G : ℝ) < M * |S.δ i - S.δ j| := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    filter_upwards [eventually_gt_atTop (2 * (Nat.card G : ℝ) / |S.δ i - S.δ j|)] with M h ne
    exact (div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr (good.inj.ne ne)))).mp h
  filter_upwards [far, eventually_ge_atTop (eta⁻¹)] with M hfar hM
  have Mp := (inv_pos.mpr eta_pos).trans_le hM
  obtain ⟨p, hp, hp', R, c, hR, hc, U, hu⟩ := back M Mp
  have sep (i j) (ne : i ≠ j) :
      2 * (Nat.card G * R) < |c * S.δ i - c * S.δ j| := by
    rw [← mul_sub, abs_mul, ← mul_assoc]
    refine (mul_lt_mul_of_pos_right (hfar i j ne) (Mp.trans_le hR)).trans_le ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
  let D : Desk := {
    B := B, s := s, G := G, r := r, S := S, good := good, p := p
    away := fun e => away (e ▸ hp)
    R := R, big := hM.trans hR, c := c, sep := sep
    W := W, W_ge := by exact_mod_cast hW
    returns := ⟨_, by simpa using inv_anti₀ (inv_pos.mpr eta_pos) hM, U, hu⟩
  }
  rw [show eta = 1 / 10^84 by norm_num [eta, xi, beta]] at hu
  have h : ReturnsLarge (axes r) S p R c W (W / xi) M := ⟨⟨_, hu⟩, desk D⟩
  exact ⟨p, hp, hp', R, c, hR, hc, h, pad h
    (div_nonneg (Nat.cast_nonneg _) xi_pos.le) good (un B)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
