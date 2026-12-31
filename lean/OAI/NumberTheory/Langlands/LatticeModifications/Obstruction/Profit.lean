module

public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Energy
public import OAI.Probability.Langlands.CallSquare

/-!
# Bill via profit integral
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction

open Probability.Langlands

open _root_.MeasureTheory Set
variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    {d : L → ℝ} {F X Y : Score L} {c k : ℝ}
variable {S H : ℝ}

lemma square_tail (h : F.InRange (-S) H) :
    2 * (∫ t in Ioi (-S), callPayoff F.law t) =
    F.pair F + 2*S*F.mean + S^2 * rk (⊤ : L) := by
  have hs : Integrable (fun x => x^2) F.law := h.l2
  have hi : Integrable (fun x => x) F.law := h.l2.l1
  rw [integral_callPayoff hi]
  trans ∫ x, x^2 + 2*S*x + S^2 ∂F.law
  · apply integral_congr_ae
    filter_upwards [Score.ae_ge_iff.mpr h.1] with x hx
    rw [max_eq_left (by linarith)]
    ring
  · have i : Integrable (fun x => x^2 + 2*S*x) F.law := hs.add (hi.const_mul _)
    rw [integral_add i (integrable_const _),
      integral_add hs (hi.const_mul _), integral_const_mul, integral_const,
      F.pair_self_eq_integral, Score.mean, smul_eq_mul, F.law_real_univ]
    ring

lemma pair_nd2 (F : Score L) : F.pair F = rk (⊤ : L) * F.nd2 0 ^ 2 := by
  rw [mass_nd2,Score.d2_zero_sq]

namespace Regular

lemma integral_profit (h : Regular d c) (r : (slope d).InRange (-S) H)
    (le : -S ≤ H) :
    (∫ t in -S..H, (asDegree d).profit t) =
      rk (⊤ : L) * ((slope d).nd2 0 ^ 2/2 + S^2/2) + S * d ⊤ := by
  have w : (∫ t in Ioi (-S), (asDegree d).profit t) =
      (∫ t in -S..H, (asDegree d).profit t) := by
    rw [intervalIntegral.integral_of_le le]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun t ht => ht.1) ?_
    rintro t ⟨a,b⟩
    rw [h.profit_eq,r.ge_eq_bot (lt_of_not_ge fun h => b ⟨a,h⟩),h.bot,rk_bot]
    ring
  have e : (asDegree d).profit = callPayoff (slope d).law :=
    funext (asDegree d).profit_eq_callPayoff
  have s := square_tail r
  rw [pair_nd2,h.mean] at s
  rw [← w,e]
  linarith only [s]

lemma integral_tilt (h : Regular d c) (hf : F.Bounded)
    (r : (plan d F).InRange (-S) H) (le : -S ≤ H) :
    (∫ t in -S..H, (asDegree (tilt d F)).profit t) =
      rk (⊤ : L) * (best d F + F.nd2 0 ^ 2/2 + S^2/2) + S * (d ⊤ + bonus F ⊤) := by
  rw [h.best_eq hf, sub_add_cancel]
  exact (h.tilt_reg hf).choose_spec.integral_profit r le

end Regular
end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction
