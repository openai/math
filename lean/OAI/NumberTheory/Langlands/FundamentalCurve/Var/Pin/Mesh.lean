module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pin.Bin
import OAI.NumberTheory.Langlands.Degree.DegreeRefine

/-!
HN bins.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

namespace Pin
open Kite
open scoped ENNReal

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] {n : ℕ}
variable {p : L → Prop} {d e : L → ℝ}

lemma exists_bin {D : Degree L} (h : Fits p d D) (hf : fuel p d ≠ ∞)
    {δ : ℝ} (hδ : 0 < δ) : ∃ (n : ℕ) (F : FlagChain L n), Bin F p d δ := by
  have l2 : D.hn.L2 := by rwa [← D.energy_ne_top, h.energy]
  have hr := rk_nonneg (⊤ : L)
  let u := δ / (rk (⊤ : L) + 1)
  have hu : 0 < u := by unfold u; positivity
  obtain ⟨n, F, m, hm, gt⟩ := D.exists_refinement l2
    (lt_min hδ (mul_pos hu hδ))
  have leg (k) := h.exact (m.tight k).ne_bot
  have rate_eq : D.meshSlope F = rate F d := by
    funext i
    unfold Degree.meshSlope rate inc
    unfold FlagChain.hi FlagChain.lo
    rw [h.rawD (leg _ : p (F.hi i)), h.rawD (leg _ : p (F.lo i))]
  rw [h.energy, rate_eq] at gt

  have e : F.chainFuel p d = fuel p d := by
    rw [← h.energy, ← D.chainFuel_tight F m.tight, h.rawP]
    refine Finset.sum_congr rfl fun i _ =>
      fuel_congr (leg _) (fun x hx => ?_)
    erw [h.rawD hx, h.rawD (x := F.lo i) (leg _)]
  have ne := ENNReal.sum_ne_top.mp (e ▸ hf : F.chainFuel p d ≠ ∞)
  have add := (ENNReal.toReal_sum ne).symm.trans (congrArg ENNReal.toReal e)
  have finite (i) : FiniteFuel (cellP p (F.le i)) (cellD d (F.le i)) :=
    ⟨h.isRaw.cell _ (leg _) (leg _), ne i (Finset.mem_univ i)⟩

  have c : ∑ i, (cash F p d i).toReal ≤ min δ (u*δ) := by
    simp_rw [fun i => (cash_value (finite i)).2, Finset.sum_sub_distrib, add,
      mul_comm (F.mass _) (_ ^ 2)]
    exact (sub_lt_comm.mp gt).le

  refine ⟨n, F, ?_, leg, rate_eq ▸ m.antitone hm, finite, add,
    le_of_le_min_left c, ?_⟩
  · intro i
    exact F.mass_pos.mpr (hm Fin.castSucc_lt_succ)
  calc
    _ ≤ ∑ i, ((cash F p d i).toReal + u^2 * F.mass i) / (2*u) :=
      Finset.sum_le_sum fun i _ => profit_bound (cash_value (finite i)).1 hu
    _ ≤ δ := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, F.sum_mass,
        div_le_iff₀ (by positivity)]
      have E : u * (rk (⊤ : L) + 1) = δ := div_mul_cancel₀ _ (by positivity)
      linarith only [congrArg (u * ·) E, le_of_le_min_right c, sq_nonneg u]

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pin
