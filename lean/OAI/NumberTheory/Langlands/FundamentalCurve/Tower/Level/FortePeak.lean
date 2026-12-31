module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.ProfileSlice
public import OAI.NumberTheory.Langlands.FundamentalCurve.EnvelopeSupply
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationPeak
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic

import OAI.NumberTheory.Langlands.Degree.DegreeProfit
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Envelopes with slope concentration
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith Filter Topology
open scoped CompactlySupported

private theorem abs_le {R : Arith} [Coherent R] {A : R.Bundle} {a b : ℝ}
    (h : A.SlopesIn a b) (r : A.rank = 1) : A.dAbs b ≤ b - a := by
  have t := h.lower ⊥
  have z : R.rank (⊥ : A.Cut).obj = 0 := by
    exact (len R.G).sb_bot _
  rw [Bundle.d_bot, z, r, sub_zero, mul_one, EReal.coe_nonneg] at t
  have p : A.dPlus b ≤ 0 := by
    rw [Bundle.dPlus_eq_profit]
    refine A.degree.profit_le fun U => ?_
    change A.d U - (b * R.rank U.obj : ℝ) ≤ (0 : ℝ)
    rw [EReal.coe_zero]
    exact EReal.sub_nonpos.mpr (h.upper U)
  rw [Bundle.dAbs, Bundle.dNeg, r]
  linarith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
  [L.CompactLaws] {s : Finset Pitch} {p q : C_c(L.CompactPt, ℝ)}

private theorem Forte.degree (hp : L.Forte s p) : L.orbitSum s p = L.divDeg p :=
  (L.divDeg_sum p (s := s) <| by rintro _ ⟨x, hx, rfl⟩; exact hp.tsupport hx).symm

/-- The two profiles can be the center and a slight perturbation of it. -/
theorem Forte.pulse [Coherent B.R] [L.EnvelopeSupply]
    (hp : L.Forte s p) (hq : L.Forte s q) (gap : ∀ x, x.label ∈ s → p x < q x) :
    ∃ u : L.H.Isogeny, u.rank = 1 ∧ L.Envelope u p q ∧
      let m := (L.horiz false).realize
      (m.bundle u.src).rank = 1 ∧
      (m.bundle u.src).dAbs (-L.divDeg p) ≤ L.divDeg q - L.divDeg p ∧
      (m.bundle u.tgt).Firm 0 := by
  obtain ⟨u, r, ⟨X, eqn⟩, e, w⟩ := sandwich s (f := p) (g := q) p.continuous q.continuous
    hp.nonneg hq.nonneg hq.off (L.venue s).isCompact hp.off gap
  rw [hq.degree, hp.degree] at w
  let m := (L.horiz false).realize
  have r' : (m.bundle u.src).rank = 1 :=
    (m.rank_eq u.src.gen).trans ((L.H.rank_iso u.gen).trans r)
  refine ⟨u, r, e, r', (abs_le w r').trans (by linarith),
    (m.rank_eq u.tgt.gen).trans r, Bundle.neutral_iff_dAbs _ |>.mp ?_⟩
  rw [eqn]
  exact (B.R.neutral_ofNG X).of_iso (m.ciso X)
