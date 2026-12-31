module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Shadow
public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Model.Label
import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Tail.TailGap

/-!
# Choosing a rational approximation in the right residue class

For a model marking our reading modulo `p^r`, we know the reading
modulo `p^r` on a whole branch at high depth: propagate the
appropriate Gauss norm test using discreteness.

We need not make any auxiliary branch choices; we do the argument
for each inertia element separately.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Lift

open ArithmeticGeometry.Langlands

open FF Filter

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
lemma radius_eq (r : ℕ) : radius p r = (p:ℝ)^(-(r:ℤ)) := by
  rw [radius, inv_pow, zpow_neg, zpow_natCast]

lemma reduction_dist {r : ℕ} {a b : ℤ_[p]} :
    dist (a : ℚ_[p]) (b : ℚ_[p]) ≤ radius p r ↔
      PadicInt.toZModPow r a = PadicInt.toZModPow r b := by
  change dist a b ≤ _ ↔ _
  rw [dist_eq_norm, radius_eq, PadicInt.norm_le_pow_iff_mem_span_pow,
    ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero]

private lemma discrete {r : ℕ} {a b : ℚ_[p]} (h : dist a b < radius p r * p) :
    dist a b ≤ radius p r := by
  rw [dist_eq_norm, radius_eq] at *
  by_cases e : a-b = 0
  · rw [e, norm_zero]; positivity
  rw [Padic.norm_eq_zpow_neg_valuation e] at *
  have hp := FF.one_lt_p p
  rw [← zpow_add_one₀ (FF.p_pos p).ne', (zpow_right_strictMono₀ hp).lt_iff_lt] at h
  exact zpow_right_mono₀ hp.le (by omega)

namespace Shadow

variable [Theory]

private lemma scale {v : Tail p} (hv : 0 < ‖v‖) {a b : ℚ_[p]} {u : ℝ} :
    dist (a • v) (b • v) ≤ u * ‖v‖ ↔ dist a b ≤ u := by
  rw [dist_eq_norm, ← sub_smul, norm_smul, mul_le_mul_iff_left₀ hv, dist_eq_norm]

private lemma improve {v x : Tail p} (hv : 0 < ‖v‖)
    {r : ℕ} {b : ℤ_[p]} {u d : ℝ}
    (lo : radius p r ≤ u) (hi : u < radius p r * p)
    (hd : d ≤ radius p r * ‖v‖)
    (hx : ∃ a : ℚ_[p], dist x (a • v) ≤ d)
    (hu : dist x ((b : ℚ_[p]) • v) ≤ u * ‖v‖) :
    dist x ((b : ℚ_[p]) • v) ≤ radius p r * ‖v‖ ∧
      ∃ a : ℤ_[p], PadicInt.toZModPow r a = PadicInt.toZModPow r b ∧
        dist x ((a : ℚ_[p]) • v) ≤ d := by
  obtain ⟨a, ha⟩ := hx
  have e := ha.trans hd
  have h := (scale hv).mp (pull_close
    (e.trans (mul_le_mul_of_nonneg_right lo hv.le)) hu)
  have t := discrete (h.trans_lt hi)
  have ht : ‖a‖ ≤ 1 := by
    rw [← dist_zero_right]
    refine bridge (t.trans (radius_le_one _ _)) ?_
    rw [dist_zero_right]; exact b.prop
  exact ⟨bridge e ((scale hv).mpr t), ⟨a, ht⟩, reduction_dist.mp t, ha⟩

variable {w c : ℕ} {A : inertia p → ℤ_[p]}

local notation "v" => FF.mu p (Cp p) tail ^ w

lemma precise [WittData] [Theta] [TLaws] [Divisors] [LocalInput p]
    (S : Shadow w c A) (m : Model p) (r : ℕ)
    (mark : ∀ g g' : inertia p, (g : Gp p) • m.pi = (g' : Gp p) • m.pi →
      PadicInt.toZModPow r (A g) = PadicInt.toZModPow r (A g')) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ k : ℕ in atTop,
      ∀ y : Tube p, k ≤ y.h → ∀ g : inertia p, (m.label y).val = (g : Gp p) • m.pi →
        ∃ a : ℤ_[p], PadicInt.toZModPow r a = PadicInt.toZModPow r (A g) ∧
          dist (S.val y) ((a : ℚ_[p]) • v) ≤ C * radius p y.h := by
  obtain ⟨C, hC, hErr⟩ := S.error
  simp_rw [← dist_eq_norm] at hErr
  refine ⟨C, hC, ?_⟩
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr (pow_ne_zero _ Frame.mu_nonzero)
  obtain ⟨u, lo, hi⟩ := exists_between
    (lt_mul_of_one_lt_right (radius_pos p r) (FF.one_lt_p p))
  have hl := mul_pos (radius_pos p r) hv
  have hlu := mul_lt_mul_of_pos_right lo hv
  filter_upwards [eventually_ge_atTop c, m.eventually_good,
    m.eventually_separated, radius_small p C hl] with k hc hm hs hk
  intro y hy g hg
  have hd : C * radius p y.h ≤ radius p r * ‖v‖ :=
    (mul_le_mul_of_nonneg_left ((radius_strictAnti p).antitone hy) hC).trans hk.le
  have high := hc.trans hy
  have low : dist (S.val y) ((A g : ℚ_[p]) • v) ≤ radius p r * ‖v‖ := by
    rw [dist_eq_norm]
    refine Tail.norm_gap (S.good.sub (Family.good_const _)) hc hm hl hlu y hy ?_ ?_
    · intro z hz
      simp only [← dist_eq_norm]
      have ez := hErr z (hz.symm ▸ high)
      rw [hz] at ez
      exact fun h => (improve hv lo.le hi hd ez h).1
    · intro g' he
      rw [S.cross _ high, ← dist_eq_norm, scale hv, reduction_dist]
      exact mark _ _ (by rw [← hs.cross y.deep hy, he, hg])
  exact (improve hv lo.le hi hd (hErr _ high) (low.trans hlu.le)).2

end Shadow
end OAI.NumberTheory.Langlands.WeightMonodromy.Lift
