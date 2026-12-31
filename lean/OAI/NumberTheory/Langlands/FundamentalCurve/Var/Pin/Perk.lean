module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pin.API
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Kite.Fuel
public import OAI.NumberTheory.Langlands.FuelChain
public import OAI.NumberTheory.Langlands.FlagChain.FuelReward

/-!
Fuel estimates for the tilt/refinement argument.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

namespace Pin
open Kite
open scoped ENNReal

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] {n : ℕ}
variable {p : L → Prop} {d e : L → ℝ}

omit [CutOK L] in
lemma rawFits {D : Degree L} (h : Fits p d D) : GoodRaw p d where
  toIsRaw := h.isRaw
  sup hx hy := h.exact (D.goodRaw.sup (h.finite hx) (h.finite hy))
  inf hx hy := h.exact (D.goodRaw.inf (h.finite hx) (h.finite hy))
  supermod := by
    intro x y hx hy
    have hx' := h.finite hx
    have hy' := h.finite hy
    simpa only [h.rawD hx, h.rawD hy, h.rawD (h.exact (D.goodRaw.sup hx' hy')),
      h.rawD (h.exact (D.goodRaw.inf hx' hy'))] using D.goodRaw.supermod hx' hy'

def fee (c : ℝ) (C x : L) := c * rk (x ⊓ C)

/-- A fee of either sign costs at most the all-space scalar. -/
lemma fee_bound (hb : p ⊥) (ht : p ⊤) (c : ℝ) (C : L) :
    FiniteFuel p (fee c C) ∧ (fuel p (fee c C)).toReal ≤ c^2 * rk (⊤ : L) := by
  let e : L → ℝ := fee c C
  have he : IsRaw p e := ⟨hb, ht, by simp [e, fee], |c| * rk C,
    fun _ _ => mul_le_mul (le_abs_self _) (rk_mono inf_le_right) (rk_nonneg _) (abs_nonneg _)⟩
  have z : IsRaw p (fun _ => 0) := ⟨hb,ht,rfl,0, fun _ _ => le_rfl⟩
  let g : L → ℝ := fun x => c * rk x
  have hg : IsRaw p g := by simpa [g] using z.shift c
  have cmp : fuel p e ≤ fuel p g := by
    apply mul_le_mul_of_nonneg_left (MeasureTheory.lintegral_mono
      fun t => ENNReal.ofReal_le_ofReal ?_) zero_le
    rcases le_or_gt t 0 with ht | ht
    · rw [IsRaw.kernel_neg ht, IsRaw.kernel_neg ht]
      unfold rawPut
      apply sub_le_iff_le_add.mpr
      apply he.profit_le
      intro x hx
      rcases le_total 0 c with hc | hc
      · have hp := hg.put_nonneg t; unfold rawPut at hp
        have h1 : e x ≤ e ⊤ := by
          simp only [e, fee, top_inf_eq]
          exact mul_le_mul_of_nonneg_left (rk_mono inf_le_right) hc
        linarith only [h1, hp, mul_le_mul_of_nonpos_left (rk_mono (le_top : x ≤ ⊤)) ht]
      · have h1 : e x - e ⊤ ≤ g x - g ⊤ := by
          simp only [e, fee, g, top_inf_eq, ← mul_sub]
          apply mul_le_mul_of_nonpos_left _ hc
          have := gap_mono_left (le_top : x ≤ ⊤) C
          rw [gap, gap, top_inf_eq] at this
          linarith
        linarith only [h1, hg.net_le hx t]
    · rw [IsRaw.kernel_pos ht, IsRaw.kernel_pos ht]
      apply he.profit_le
      intro x hx
      rcases le_total 0 c with hc | hc
      · exact (sub_le_sub_right (mul_le_mul_of_nonneg_left (rk_mono inf_le_left) hc) _).trans
          (hg.net_le hx t)
      · exact (sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg hc (rk_nonneg _)).trans
          (mul_nonneg ht.le (rk_nonneg _)))).trans (hg.profit_nonneg t)
  have fg : fuel p g = about p (fun _ => 0) (-c) := by simp [about, g]
  have ze := z.fuel_zero rfl (fun _ _ => le_rfl)
  have ng : fuel p g ≠ ∞ := by rw [fg, about_ne_top z, ze]; simp
  refine ⟨⟨he, ne_top_of_le_ne_top ng cmp⟩, (ENNReal.toReal_mono ng cmp).trans ?_⟩
  rw [fg, about_real z (by rw [ze]; simp), ze]
  simp [mul_comm]

lemma perturb (h : FiniteFuel p d) (c : ℝ) (C : L) (he : e = fun x => d x + fee c C x) :
    FiniteFuel p e ∧
    (fuel p e).toReal ≤ 2 * ((fuel p d).toReal + c^2 * rk (⊤ : L)) := by
  obtain ⟨f,g⟩ := fee_bound h.isRaw.bot h.isRaw.top c C
  rw [he]
  refine ⟨h.add f, (ENNReal.toReal_mono ?_ (h.isRaw.fuel_add_le f.isRaw)).trans ?_⟩
  · exact ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.mpr ⟨h.ne, f.ne⟩)
  · rw [ENNReal.toReal_mul, ENNReal.toReal_add h.ne f.ne, ENNReal.toReal_ofNat]
    gcongr


lemma reward_real (F : FlagChain L n) (h : FiniteFuel p d) (hp : ∀ k, p (F.cut k))
    {s} (hs : Antitone s) : F.reward d s ≤ (fuel p d).toReal := by
  rw [← EReal.coe_le_coe_iff, EReal.coe_ennreal_toReal h.ne]
  exact F.reward_le_fuel h.isRaw hp hs

lemma profit_bound (h : FiniteFuel p d) {u : ℝ} (hu : 0 < u) :
    rawProfit p d 0 ≤ ((fuel p d).toReal + u^2 * rk (⊤ : L)) / (2*u) := by
  refine h.isRaw.profit_le fun x hx => ?_
  let F := FlagChain.two x
  let s : Fin 2 → ℝ := ![u,0]
  have hs : Antitone s := by
    intro i j e
    fin_cases i <;> fin_cases j <;> simp_all [s, hu.le]
  have hp : ∀ k, p (F.cut k) := by
    intro k
    fin_cases k
    · exact h.isRaw.bot
    · exact hx
    · exact h.isRaw.top
  have := reward_real F h hp hs
  simp [FlagChain.reward, FlagChain.readout, FlagChain.normSq, FlagChain.mass,
    Fin.sum_univ_two, s, F, h.isRaw.zero] at this
  rw [le_div_iff₀ (by positivity)]
  linarith only [this, mul_le_mul_of_nonneg_left (rk_mono (le_top : x ≤ ⊤)) (sq_nonneg u)]

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pin
