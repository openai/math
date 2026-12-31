module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Trading
import OAI.NumberTheory.Langlands.FuelProfit
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.EnergyBasic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

open Entangle MeasureTheory Filter Set Topology
open scoped ENNReal Matrix.Norms.Elementwise


namespace Flow

variable {f g : ℝ → ℝ} (hf : Flow f) {p : ℝ}

include hf

lemma mono : Monotone (tranche f) := fun _ _ h =>
  mul_le_mul_of_nonneg_left
    (setIntegral_mono_set hf.cont.integrableOn_Ioc (.of_forall hf.nn)
      (.of_forall (Ioc_subset_Ioc le_rfl h))) (by norm_num)

lemma diff (hp : 0 ≤ p) {q} (hq : p ≤ q) :
    tranche f q - tranche f p = 2 * ∫ t in Ioc p q, f t := by
  unfold tranche
  rw [← intervalIntegral.integral_of_le (hp.trans hq),
    ← intervalIntegral.integral_of_le hp,
    ← intervalIntegral.integral_of_le hq,
    ← intervalIntegral.integral_add_adjacent_intervals (b := p)
      (hf.cont.intervalIntegrable _ _) (hf.cont.intervalIntegrable _ _)]
  ring

lemma transfer (hg : Flow g) (fin : liquid g ≠ ∞) (hp : 0 ≤ p)
    (le : ∀ t : ℝ, p ≤ t → f t ≤ g t) :
    liquid f ≠ ∞ ∧
    (liquid f).toReal ≤ tranche f p + ((liquid g).toReal - tranche g p) := by
  have nn := sub_nonneg.mpr (hg.finite_ceiling fin hp)
  have n := add_nonneg (hf.tranche_nn p) nn
  have e := (hf.ceiling n).mpr (by
    intro q hq
    rcases le_total q p with h|h
    · exact (hf.mono h).trans (le_add_of_nonneg_right nn)
    · have : tranche f q - tranche f p ≤ tranche g q - tranche g p := by
        rw [hf.diff hp h,hg.diff hp h]
        exact mul_le_mul_of_nonneg_left (setIntegral_mono_on hf.cont.integrableOn_Ioc
          hg.cont.integrableOn_Ioc measurableSet_Ioc fun t ht => le t ht.1.le) (by norm_num)
      linarith [hg.finite_ceiling fin hq])
  exact ⟨(lt_of_le_of_lt e ENNReal.ofReal_lt_top).ne,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top e).trans_eq (ENNReal.toReal_ofReal n)⟩

lemma triangle {R s : ℝ} (hs : 0 ≤ s)
    (h : ∀ t : ℝ, R * (s-t) ≤ f t) :
    R * s^2 ≤ tranche f s := by
  rw [tranche, ← intervalIntegral.integral_of_le hs,two_mul]
  have sub : (∫ t in (0:ℝ)..s, f (s-t)) = ∫ t in (0:ℝ)..s, f t := by
    simp [intervalIntegral.integral_comp_sub_left]
  have c : Continuous (fun t => f t + f (s-t)) :=
    hf.cont.add (hf.cont.comp (continuous_const.sub continuous_id'))
  nth_rw 2 [← sub]
  rw [← intervalIntegral.integral_add (hf.cont.intervalIntegrable _ _)
    ((show Continuous (fun t => f (s-t)) from
      hf.cont.comp (continuous_const.sub continuous_id')).intervalIntegrable _ _)]
  have e : R*s^2 = ∫ _t in (0:ℝ)..s, R*s := by rw [intervalIntegral.integral_const,smul_eq_mul]; ring
  rw [e]
  exact intervalIntegral.integral_mono hs intervalIntegrable_const (c.intervalIntegrable _ _)
    (fun t => by dsimp; linarith [h t,h (s-t)])

end Flow

namespace Ledger

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  (c : Chart L (Fin 2)) {U : Test₂} {p : ℝ}

lemma glimpse (hu : U ∈ ST.K) (hp : 0 < p) {R v : ℝ}
    (mass : rk (⊤ : L) = R) (price : c.d U ⊤ = R*v) :
    R*v^2 ≤ tranche ((ledger c).bill U) p + R*v^4/p^2 := by
  have r0 : 0 ≤ R := mass ▸ rk_nonneg _
  have b := (valid c hu).bill
  rcases le_total p |v| with hi|lo
  · apply le_add_of_nonneg_of_le (b.tranche_nn p)
    rw [le_div_iff₀ (by positivity),show v^4 = v^2 * v^2 from by ring, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ hp.le hi 2).trans_eq (sq_abs _)) (by positivity)
  · apply le_add_of_le_of_nonneg _ (by positivity)
    apply le_trans _ (b.mono lo)
    rw [← sq_abs]
    apply b.triangle (abs_nonneg v)
    intro t
    have h := c.raw hu
    have a := h.profit_nonneg t
    have b' := h.profit_nonneg (-t)
    have d := h.net_le c.reg_top t
    have e := h.net_le c.reg_top (-t)
    unfold Book.bill Book.put ledger
    dsimp only
    rw [price,mass] at *
    rcases le_total v 0 with h|h
    · rw [abs_of_nonpos h]; linarith
    · rw [abs_of_nonneg h]; linarith

lemma transfer {g} (hg : Flow g) (fin : liquid g ≠ ∞)
    (hu : U ∈ ST.K) (hp : 0 ≤ p)
    (le : ∀ t : ℝ, p ≤ t → (ledger c).bill U t ≤ g t) :
    c.w U ≠ ∞ ∧
    (c.w U).toReal ≤ tranche ((ledger c).bill U) p + ((liquid g).toReal - tranche g p) ∧
    (c.w U).toReal ≤ (liquid g).toReal + 4*p^2*rk (⊤ : L) := by
  have b := (valid c hu).bill
  obtain ⟨fin',t⟩ := b.transfer hg fin hp le
  rw [value c hu]
  refine ⟨fin',t,?_⟩
  have r0 := rk_nonneg (⊤ : L)
  have cf : Flow (fun _ => 2*p*rk (⊤ : L)) :=
    ⟨continuous_const,fun _ => by positivity,antitone_const⟩
  have h := b.compare (hg.add cf) (p := p) (by
    intro x hx
    have v := (le p le_rfl).trans (hg.anti hx.2)
    change rawProfit _ _ _ + rawPut _ _ _ ≤ _ at v ⊢
    have a := (abs_le.mp ((c.raw hu).profit_lipschitz x p)).2
    have d := (abs_le.mp ((c.raw hu).put_lipschitz (-x) (-p))).2
    rw [abs_of_nonpos (sub_nonpos.mpr hx.2)] at a
    rw [abs_of_nonneg (sub_nonneg.mpr (neg_le_neg hx.2))] at d
    linarith [mul_nonneg r0 hx.1.le])
  rw [hg.tranche_add cf] at h
  nth_rw 3 [tranche] at h
  rw [
    setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le hp] at h
  linarith

end Ledger
end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
