module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Tilt.TiltFrame
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltTensor
import OAI.NumberTheory.Langlands.Score.PairCap
import OAI.NumberTheory.Langlands.Majorant
import OAI.NumberTheory.Langlands.Degree.HNMean

/-!
# Budget estimate from tensor HN

Take a majorant of d on C by
`cost(Y) + N + r * rk Y`, where cost is a sum of distances to two
targets. Tilt by adding bonuses on the targets, so this becomes an
affine bound.

On the tensor product, tilted degree on X is bounded by pairing X
with the product HN. The difference vs pairing X with just the second
factor HN is controlled by first-factor call prices, hence by the given
affine bound. This transfers the original majorant to the product with
one extra term, pairing X with second factor HN. Bound the term by the
rank cap.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Tilt

open Probability.Langlands

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} (C S : R.Bundle)

section Proof

variable [Ambient R]

local notation "P" => Sb.pair C.gen S.gen
local notation "ρ" => rk (⊤ : S.Cut)
local notation "T" => C.tensor S

private theorem bound_call (D : Degree C.Cut) (M t : ℝ)
    (h : ∀ u, D u ≤ ((M + t * rk u : ℝ) : EReal)) :
    callPayoff D.hn.law t ≤ M := by
  rw [← D.profit_eq_callPayoff]
  refine D.profit_le fun u => ?_
  rw [Degree.net, EReal.sub_le_iff_le_add (by simp) (by simp), ← EReal.coe_add]
  exact h u

private theorem product_majorant {D E H} (ht : C.Perturbation S D E H)
    (X : (T).Cut) (M t : ℝ) (h : ∀ u, D u ≤ ((M + t * rk u : ℝ) : EReal)) :
    H X ≤ ((ρ * M + t * rk X + ((P).rightHom.mapScore E.hn).pair (.ind X) : ℝ) : EReal) := by
  have hh : H.hn = (P).tensor D.hn E.hn := by
    obtain ⟨_, _, _, l, f, g, rfl, rfl, rfl⟩ := ht
    exact C.hn_tilt_tensor S l f g
  apply (H.le_pair_hn X).trans
  rw [hh, EReal.coe_le_coe_iff]
  have e := Score.pair_ind_tensor_le P D.hn_l1 E.hn_l1 X t
  have hm := mul_le_mul_of_nonneg_left (bound_call C D M t h) (rk_nonneg (⊤ : S.Cut))
  linarith only [e, hm]

private def twice {a : ℝ} (ha : 0 ≤ a) : NNReal := ⟨2 * a, by positivity⟩

private theorem tilt_bound (Y Z : C.Cut) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u : C.Cut) (K : ℝ) :
    (C.degree + twice ha • Degree.cut Y +
        twice hb • Degree.cut Z) u ≤ K ↔
    C.d u ≤ ((K + a * dist u Y + b * dist u Z - a * rk Y - b * rk Z -
      (a + b) * rk u : ℝ) : EReal) := by
  simp only [Degree.add_apply, Degree.smul_apply, Degree.cut_apply, ← EReal.coe_mul]
  rw [add_assoc, ← EReal.coe_add, ← EReal.le_sub_iff_add_le (by simp) (by simp),
    ← EReal.coe_sub]
  have e (Y : C.Cut) : dist u Y = rk u + rk Y - 2 * rk (u ⊓ Y) := by
    rw [dist_eq_rdist, rdist, gap, gap, inf_comm Y]
    ring
  rw [e, e]
  change (C.d u ≤ ((K - (2*a * rk (u ⊓ Y) + 2*b * rk (u ⊓ Z)) : ℝ) : EReal)) ↔ _
  ring_nf

private theorem penalty_transfer (X : (T).Cut) {Y Z a b N r}
    (pen : Penalty C Y Z a b N r) :
    (T).d X ≤ ((a * dist X ((P).left Y) + b * dist X ((P).left Z) + N * ρ + r * rk X +
      ((P).rightHom.mapScore S.degree.hn).pair (.ind X) : ℝ) : EReal) := by
  have h : C.Perturbation S C.degree S.degree (T).degree :=
    ⟨_, _, _, .nil, by simp, by simp, by simp, by simp, (Bundle.tilt_nil _).symm⟩
  have h := (C.stable_perturbation S).left_cut h Y (twice pen.left)
  have h := (C.stable_perturbation S).left_cut h Z (twice pen.right)
  have hh := product_majorant C S h X (N + a * rk Y + b * rk Z) (r+a+b) (fun u => by
    rw [tilt_bound]
    refine (pen.bound u).trans (EReal.coe_le_coe_iff.mpr (le_of_eq ?_))
    ring)
  rw [tilt_bound, (P).rk_left, (P).rk_left] at hh
  refine hh.trans (EReal.coe_le_coe_iff.mpr (le_of_eq ?_))
  ring

theorem wholeBound : WholeBound C S := by
  intro X h Y Z a b N r hn cap pen cost
  have hX : (T).d X ≤ ((cost + N * ρ + r * rk X +
      ((P).rightHom.mapScore S.degree.hn).pair (.ind X) : ℝ) : EReal) :=
    penalty_transfer C S X pen
  constructor
  · intro M t hb
    refine hX.trans (EReal.coe_le_coe_iff.mpr ?_)
    have he := (Score.pair_ind_le_call (P).rightHom S.degree.hn_l1 cap t).trans
      (mul_le_mul_of_nonneg_left (bound_call S S.degree M t hb) hn)
    linarith only [he]
  · intro hx
    refine hX.trans (EReal.coe_le_coe_iff.mpr ?_)
    have he := Score.pair_ind_le_mean (P).rightHom S.degree.hn_l1 cap hx
    have e : S.degree.total = S.deg := by
      change (S.d ⊤).toReal = _
      rw [Bundle.d_top, EReal.toReal_coe]
    rw [Degree.mean_hn, e] at he
    linarith only [he]

end Proof

theorem proved : TiltAPI where
  tiltLaws C _ _ _ := tiltLaws_of_whole _ _ _ _ (fun t => wholeBound C t)

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Tilt
