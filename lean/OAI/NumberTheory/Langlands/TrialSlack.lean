module

public import OAI.NumberTheory.Langlands.Search.Trial
public import OAI.NumberTheory.Langlands.Search.Fixed
public import OAI.NumberTheory.Langlands.Degree.LovaszDefs
import OAI.NumberTheory.Langlands.Degree.HN
import OAI.NumberTheory.Langlands.Degree.HNMean
import OAI.NumberTheory.Langlands.ScoreDegree
import OAI.NumberTheory.Langlands.Score.ScoreCall
import OAI.NumberTheory.Langlands.Score.Bounds
import OAI.NumberTheory.Langlands.PairInd

/-!
# Trial transports zero heights
-/

set_option autoImplicit false
namespace OAI.NumberTheory.Langlands

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    {D : Degree L} {f g : Score L}

namespace Degree

omit [CutOK L] in
lemma Neutral.net_le (h : D.Neutral) (E : Degree L) (t u) :
    (D + E).net t u ≤ E.net t u := by
  rw [net,add_apply, net,sub_eq_add_neg,sub_eq_add_neg]
  exact add_le_add (by simpa using add_le_add (h.1 u) (le_refl (E u))) le_rfl

lemma Neutral.pinned (h : D.Neutral) (hf : f.L1)
    (hle : ∀ t, f.degree.profit t ≤ (D + f.degree).profit t) :
    (D + f.degree).hn = f ∧ ∀ t, D (f.ge t) = 0 := by
  have any (a) :
      f.degree.IsOpt a ((D+f.degree).hn.ge a) ∧
        f.degree.profit a = (D+f.degree).profit a := by
    have m := h.net_le f.degree a ((D+f.degree).hn.ge a)
    rw [net_hn_ge] at m
    exact ⟨(net_le_profit ..).antisymm ((EReal.coe_le_coe_iff.mpr (hle a)).trans m),
      (hle a).antisymm (EReal.coe_le_coe_iff.mp (m.trans (net_le_profit ..)))⟩
  have e := Score.hn_degree hf
  have eq : (D + f.degree).hn = f :=
    (IsHN.eq (fun a => (any a).1)).trans e
  refine ⟨eq, fun t => ?_⟩
  have e1 := (any t).1.degree_eq
  have e2 := ((D + f.degree).opt_hn_ge t).degree_eq
  rw [add_apply, e1,(any t).2, eq] at e2
  refine (h.1 _).antisymm ?_
  rw [add_comm] at e2
  exact EReal.addLECancellable_coe _ (by rw [add_zero]; exact e2.ge)

public lemma Neutral.hn_of_levels (h : D.Neutral) (hf : f.L1) (h0 : ∀ t, D (f.ge t) = 0) :
    (D + f.degree).hn = f := by
  refine (h.pinned hf ?_).1
  intro t
  rw [← EReal.coe_le_coe_iff, ← net_hn_ge,Score.hn_degree hf]
  refine le_trans ?_ ((D + f.degree).net_le_profit t (f.ge t))
  rw [net,net,add_apply,h0,zero_add]

end Degree

namespace Search

lemma Trial.witness (h : Trial D (fun u => f.pair (.ind u)) g) (hd : D.Neutral) (t : ℝ) :
    ∃ u, ↑(t * rk u + f.mean - f.pair (.ind u)) - D u ≤
      ↑((g ⊓ .constant t).mean) := by
  obtain ⟨u,_,hu⟩ := trial_increment.mp h t ⊤
  rw [hd.2,zero_add,Score.pair_ind_top,Score.pair_ind_top] at hu
  refine ⟨u, (EReal.sub_le_iff_le_add (by simp) (by simp)).mpr ?_⟩
  rw [add_comm _ (D u), add_sub_assoc,EReal.coe_add, add_comm]
  refine (add_le_add hu le_rfl).trans ?_
  rw [add_assoc, ← EReal.coe_add,sub_add_cancel]

lemma Trial.pinned (h : Trial D (fun u => f.pair (.ind u)) f) (hd : D.Neutral)
    (hf : f.L1) :
    ∀ t, D (f.ge t) = 0 := by
  refine (hd.pinned hf ?_).2
  intro t
  obtain ⟨u,_,hu⟩ := h t ⊤
  dsimp only at hu
  rw [hd.2,zero_add,Score.pair_ind_top,Score.pair_ind_top,← Score.callPayoff_add_inf hf t]
    at hu
  rw [← EReal.coe_le_coe_iff]
  refine le_trans ?_ ((D+f.degree).net_le_profit t u)
  rw [Degree.profit_eq_callPayoff, Score.hn_degree hf,Degree.net,Degree.add_apply,
    Score.degree_apply hf]
  rw [add_comm, EReal.coe_add, sub_eq_add_neg, EReal.coe_add,EReal.coe_neg,
    ← add_assoc] at hu
  rw [sub_eq_add_neg]
  refine EReal.addLECancellable_coe ((f ⊓ Score.constant t).mean) (hu.trans ?_)
  exact le_of_eq (by ac_rfl)

variable {M : Type} [CompleteLattice M] [Ranked M] [CutOK M] {E : Degree M}
    {S : Score L → Score M}

public lemma Slack.of_trial (hd : D.Neutral) (he : E.Neutral)
    (hb : ∀ f, f.Bounded → (S f).Bounded)
    (h : ∀ f, f.Bounded → Trial E (fun u => (S f).pair (.ind u)) (S (D + f.degree).hn)) :
    Slack D E S where
  trial hf := (h _ hf).witness he
  neutral hf h0 := by
    have hh := h _ hf
    rw [hd.hn_of_levels hf.l2.l1 h0] at hh
    exact hh.pinned he (hb _ hf).l2.l1

end Search
end OAI.NumberTheory.Langlands
