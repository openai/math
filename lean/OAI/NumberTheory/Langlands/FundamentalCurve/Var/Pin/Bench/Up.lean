module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pin.Extras
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pin.Bench.Clip
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pin.Bench.Budget

/-!
Net budget of a branch.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

namespace Pin
open Kite
open scoped ENNReal

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] {n : ℕ}
variable {J : Type} [Fintype J]

namespace Bench

variable {b : Bench L} (h : b.Ready)
variable {F : FlagChain L n} {B T D δ p : ℝ} {V C : L}
variable (m : Bin F b.reg (b.raised B C) δ)

local notation "s" => rate F (b.raised B C)
open FlagChain

include h m

lemma read_extra (hB : 0 < B) (p : ℝ) {t : J → ℝ} (ht : ∀ j, 0 ≤ t j)
    {K : J → L} (hk : ∀ j, b.reg (K j)) :
    B * extra p t K C + ∑ j, t j * b.v (K j) ≤
      F.readout (extra p t K) s + ∑ j, t j * δ := by
  obtain ⟨_,f⟩ := h.fits hB C
  have er : F.readout rk s = B * rk C := by
    calc
      _ = ∑ i, inc F (b.raised B C) i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← rate_inc, mul_comm]
        rfl
      _ = _ := by
        unfold inc
        rw [F.sum_sub]
        simp [raised, fee, h.centered, h.good.zero]
  rw [extra_read, er]
  unfold extra
  rw [mul_add, Finset.mul_sum, add_right_comm, ← Finset.sum_add_distrib,
    add_right_comm (∑ _, _ * F.bonus _ _), ← Finset.sum_add_distrib]
  refine add_le_add (Finset.sum_le_sum fun j _ => ?_) (le_of_eq (by ring))
  rw [mul_left_comm, add_comm (_ * (B * _)), ← mul_add, ← mul_add, bonus_eq_sum]
  exact mul_le_mul_of_nonneg_left (m.support (rawFits f) (hk j)) (ht j)

lemma pin_total (hV : b.finite V) (hT : 0 < T) :
    b.pin T V C ≤ F.bonus (rate F b.h) V +
      ∑ i, (b.branch F i).pin T (project F i V) (project F i C) := by
  simp only [pin, branch, trim, Finset.sum_sub_distrib, project, bonus_eq_sum,
    ← Finset.mul_sum, ← add_sub_assoc, add_sub_cancel_left]
  exact sub_le_sub (F.le_sum_cellD h.horizontal
    (fun k => h.extends_cut (m.leg k)) hV)
    (mul_le_mul_of_nonneg_left (project_dist F V C) hT.le)

lemma branches (hV : b.finite V) (hT : 0 < T) (hB : 0 < B) (hD : 1 ≤ D)
    (p : ℝ) {t : J → ℝ} (ht : ∀ j, 0 ≤ t j) {K : J → L} (hk : ∀ j, b.reg (K j))
    {ε} (he : (∑ j, t j) * δ + T * (2*δ + δ/B) ≤ ε) :
    b.Branches F D B T V C p t K ε := by
  obtain ⟨fin,bud⟩ := budget h m (zero_lt_one.trans_le hD)
  refine ⟨m.leg,m.pos,fin,bud,?_⟩

  have y := tax h m hD hB.le (extra_lip p ht K) V
  have cap := cap_read p ht K h m.leg ((cap_mono B).comp_antitone m.anti)
    hB.le (fun _ => ⟨le_min hB.le (le_max_left ..), min_le_left ..⟩)
  have read := read_extra h m hB p ht hk
  rw [← Finset.sum_mul] at read
  have lip := mul_le_mul_of_nonneg_left (le_of_abs_le (extra_lip p ht K V C)) hB.le
  have pn := mul_le_mul_of_nonneg_left (pin_total h m hV hT) hB.le
  rw [pin] at pn
  have rs := mul_le_mul_of_nonneg_left (residual_bound m hB) hT.le
  rw [gain, charge_extra, cost, mul_add B (_ * rdist V C), mul_div_cancel₀ _ hB.ne']
  linarith only [he, y, cap, read, lip, pn, rs]

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pin.Bench
