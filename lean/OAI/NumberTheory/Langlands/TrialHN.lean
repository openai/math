module

public import OAI.NumberTheory.Langlands.Search.Trial
public import OAI.NumberTheory.Langlands.Degree.HNDefs
public import OAI.NumberTheory.Langlands.RankedInterval
import OAI.NumberTheory.Langlands.Majorant
import OAI.NumberTheory.Langlands.PairInd

/-!
# Trial for slope distributions
-/

open MeasureTheory

namespace OAI.NumberTheory.Langlands

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

open Search

public theorem Degree.trial (D : Degree L) {d : L → EReal} {q : L → ℝ}
    (he : ∀ x, D x = d x + q x) : Trial d q D.hn := by
  intro t v
  simp only [← he]
  by_cases hv : D v = ⊥
  · exact ⟨v, le_rfl, by simp [hv]⟩
  obtain ⟨u, hu⟩ := (D.low hv).exists_isOpt t
  refine ⟨u.val, u.upper, ?_⟩
  have H := D.sub_profit_low_le_pair hv t
  rw [EReal.sub_le_iff_le_add (.inr (EReal.coe_ne_top _))
    (.inr (EReal.coe_ne_bot _)), ← hu, net_low] at H
  convert H using 1
  rw [net, EReal.coe_sub, sub_eq_add_neg, sub_eq_add_neg,
    ← add_assoc, add_comm (D u.val), add_assoc]

public theorem Score.pair_ind_slice_low {a : L} (p : Score L)
    (v : RankIcc (bot_le : ⊥ ≤ a)) :
    (p.slice bot_le).pair (.ind v) = p.pair (.ind v.val) := by
  rw [Score.pair_ind, Score.pair_ind]
  suffices (p.slice bot_le).cutLaw v = p.cutLaw v.val by rw [this]
  refine Score.cutLaw_eq _ _ (fun t => ?_)
  rw [Score.cutLaw_real_Ici, RankIcc.rk_eq, RankIcc.val_inf, ge_slice, RankIcc.val_cut,
    sup_bot_eq, inf_assoc, inf_eq_right.mpr v.upper, rk_bot, sub_zero]

public theorem Score.slice_cap {a b : L} (p : Score L) (h : a ≤ b) (t) :
    (p ⊓ .constant t).slice h = p.slice h ⊓ .constant t := by
  ext
  simp only [ge_slice, RankIcc.val_cut, ge_inf, ge_constant]
  split <;> simp

public theorem Search.Trial.low {d : L → EReal} {q : L → ℝ} {p : Score L}
    (h : Trial d q p) (a : L) :
    Trial (fun u => d u.val) (fun u => q u.val) (p.slice (bot_le : ⊥ ≤ a)) := by
  intro t v
  obtain ⟨u, hu, hu'⟩ := h t v.val
  refine ⟨⟨u, bot_le, hu.trans v.upper⟩, hu, ?_⟩
  rw [← Score.slice_cap, Score.pair_ind_slice_low, RankIcc.rk_eq, rk_bot, sub_zero]
  exact hu'

end OAI.NumberTheory.Langlands
