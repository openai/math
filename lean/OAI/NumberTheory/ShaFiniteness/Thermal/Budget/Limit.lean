module

public import OAI.NumberTheory.ShaFiniteness.Thermal.Budget.Minimum

/-!
## Passing the multiscale budget to the tangent

Over the bounded threshold window, convergence of the excess is
uniform and the integral of minimum regret therefore enters the
second-order gain. This gives small total budgets both for guessing and
for regret (at each dyadic scale and each probe).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Thermal.Frame
open MeasureTheory
open OAI.NumberTheory.HeckeWeil.AR Real Filter
open scoped Topology BigOperators

universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L} (r : Frame D) (n : ℕ)

/-- Integrated regret on the window. -/
def bill (c : ℝ) := ∫ z in Set.Icc (-(2*M p)) (2*M p), r.q n c z

lemma bill_nn {c} (hc : 0 < c) : 0 ≤ r.bill n c :=
  integral_nonneg (r.q_nn n hc)

lemma lim_gain {c} (hc : 0 < c) :
    Tendsto (fun b => b.gain n (b.t*c)) r.u (𝓝 (r.baseline + K p * r.bill n c)) := by
  refine (r.lim_free hc).add (Tendsto.const_mul _ ?_)
  let s := Set.Icc (-(2*M p)) (2*M p)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let d := ε / (volume.real s + 1)
  have dp : 0 < d := by unfold d; positivity
  have h : ∀ᶠ b in r.u, ∀ z ∈ s, dist (b.excess n (b.t*c) z) (r.q n c z) < d := by
    refine ultra_uniform isCompact_Icc fun _ _ z _ hz => ?_
    have e := (r.lim_excess n hc hz).dist (((r.q_cont n hc).tendsto _).comp hz)
    rw [dist_self] at e
    exact e.eventually (gt_mem_nhds dp)
  filter_upwards [h] with b hb
  rw [bill, dist_eq_norm, ← integral_sub
    (b.excess_int n (mul_pos b.pos hc)).integrableOn
    ((r.q_cont n hc).continuousOn.integrableOn_compact isCompact_Icc)]
  refine (norm_setIntegral_le_of_norm_le_const (C := d)
    (s := s) isCompact_Icc.measure_lt_top (fun z hz => ?_)).trans_lt ?_
  · rw [← dist_eq_norm]
    exact (hb z hz).le
  · refine (mul_lt_mul_of_pos_left (lt_add_of_pos_right _ zero_lt_one) dp).trans_eq ?_
    exact div_mul_cancel₀ _ (by positivity)

theorem bill_budget :
    ∀ᶠ b in r.u,
      K p * (𝔼 k : Scales p, r.bill n (scale k)) + b.aux b.I ≤ 5 * δ p := by
  have step (c) (hc : 0 < c) :
      ∀ᶠ b in r.u, (1/2 - 2*δ p) + K p * r.bill n c ≤
        ((b.test n (b.t*c)).value b.I - b.X.game.value b.I) / (b.t*c)^2 := by
    have h : Tendsto (fun b => b.t^3) r.u (𝓝 0) := by simpa using r.lim.pow 3
    filter_upwards [
      (r.lim_gain n hc).eventually (le_mem_nhds (add_lt_add_left
        (show 1/2 - 2*δ p < r.baseline by linarith [r.baseline_ge, δ_pos p]) _)),
      h.eventually (ge_mem_nhds (mul_pos hc (M_pos p)))]
      with b hb ht
    refine hb.trans (b.gain_le n (mul_pos b.pos hc) ?_)
    rw [mul_assoc, show b.t^4 = b.t * b.t^3 by ring]
    exact mul_le_mul_of_nonneg_left ht b.pos.le
  filter_upwards [eventually_all.mpr (fun k : Scales p => step _ (scale_pos k))]
    with b hb
  have e := (add_le_add_left (avg_le hb) (b.aux b.I)).trans_lt (b.pays n)
  have := δ_pos p
  replace e := e.trans_le (mul_le_of_le_one_right (by positivity) b.value_le)
  rw [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect] at e
  linarith

lemma aux_small : ∀ᶠ b in r.u, b.aux b.I ≤ 5 * δ p :=
  (r.bill_budget 0).mono fun _ hb => le_of_add_le_of_nonneg_right hb
    (mul_nonneg (K_pos p).le (avg_nn fun k => r.bill_nn _ (scale_pos k)))

lemma bill_small (k : Scales p) : r.bill n (scale k) ≤ 1 / p.P^850 := by
  obtain ⟨b,hb⟩ := (r.bill_budget n).exists
  have h := (le_div_iff₀' (K_pos p)).mpr
    (le_of_add_le_of_nonneg_left hb (b.budget.nn _))
  refine (single_le_avg (fun i : Scales p => r.bill_nn n (scale_pos i)) k).trans
    ((mul_le_mul_of_nonneg_left h (N_pos _).le).trans ?_)
  simp only [N, Scales, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  money

end OAI.NumberTheory.ShaFiniteness.Thermal.Frame
