module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pulses
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ParlorBasic

/-!
# One-grade price click changes a fee target
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open Slide Filter Topology

variable {M : ModeAlg} {ι L : Type} [Fintype ι] [CompleteLattice L] [Ranked L]
  {K : Kite M ι L} {n : ℕ}
variable {G F : FlagChain L n} {C : ∀ i, G.Cell i} {J : ∀ i, F.Cell i}
variable {p q : Price n} {i : Fin n} {A B R η δ ε l : ℝ}
variable {x : M.Probe ι} {Y : M.Sq ι}

/-- Price after subtracting fee at lo. -/
def shared (p : Price n) (i : Fin n) (l : ℝ) : Price n :=
  fun j => if j < i then p j else p j - l

namespace Click

variable (h : Click R p q i l)
include h

lemma at_i : shared p i l i = q i := by simp [shared, h.step]

lemma mono_shared : Monotone (shared p i l) := by
  intro j k hj
  by_cases e : k < i
  · simpa [shared,e,lt_of_le_of_lt hj e] using h.before.1 hj
  by_cases f : j < i
  · have b := h.after.1 f.le
    simp only [shared,ite_eq_left f,ite_eq_right e]
    have c := h.before.1 (le_of_not_gt e)
    rw [h.step i,ite_eq_left rfl] at c
    rw [h.step j, ite_eq_right f.ne]; linarith
  simpa [shared,e,f] using h.before.1 hj

lemma ascend_shared : Ascend (shared p i l) R := by
  refine ascend h.mono_shared (fun j => ?_)
  rcases lt_or_ge j i with e|e
  · simpa [shared,e] using (abs_le.mp (box_cost h.before j)).1
  · exact (abs_le.mp (box_cost h.after i)).1.trans (by rw [← h.at_i]; exact h.mono_shared e)

end Click

open scoped NNReal

def tick {S : Type} (Y : Fin (n+1) → S) (p : Price n) (i : Fin n) (l R : ℝ) (c : S) : CutTilt S :=
  (l.toNNReal,c)::pulses Y (shared p i l) R

lemma tick_map {S S'} (Y : Fin (n+1) → S) (c : S) (f : S → S') :
    (tick Y p i l R c).refMap f = tick (f ∘ Y) p i l R (f c) := by
  rw [tick,CutTilt.refMap_cons,pulses_map]; rfl

variable [CutOK L] (G) (d : Degree L)

lemma pressure_hm {t : ℝ} {J : CutTilt L}
    (e : ∀ u, G.charge p u = J.charge u - t * rk u) :
    G.pressure d p = hm d t J := by
  apply EReal.coe_eq_coe_iff.mp
  rw [G.coe_pressure,hm,Degree.coe_capacity]
  refine iSup_congr fun u => ?_
  rw [iSup_pos le_top,e,d.add_charges_reward,Degree.reward,add_assoc,
    ← EReal.coe_add, sub_eq_add_neg, ← EReal.coe_neg]
  ring_nf

lemma pulse_price {t : ℝ} (h : Ascend p t) :
    G.pressure d p = hm d t (pulses G.cut p t) :=
  pressure_hm _ _ (pulse_charge G h)

lemma charge_shift (p : Price n) (r u) :
    G.charge (shift p r) u = G.charge p u + r * rk u := by
  rw [← G.charge_const r u, ← G.charge_add]; rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma charge_shared (p : Price n) (l : ℝ) (i u) :
    G.charge (shared p i l) u = G.charge p u - l * gap u (G.lo i) := by
  have e : G.charge (shared p i l) u =
      G.charge p u - l * rk u +
      l * ∑ j : Fin n, if j < i then rk (RankIcc.cut (G.le j) u) else 0 := by
    rw [← G.charge_const,Finset.mul_sum,FlagChain.charge,FlagChain.charge,
      FlagChain.charge, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]

    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [shared]; split <;> ring
  have m := FlagChain.tally (fun k => rk (u ⊓ G.cut k)) i.castSucc
  simp only [Fin.castSucc_lt_castSucc_iff,G.cut_zero,inf_bot_eq,rk_bot,sub_zero] at m
  rw [e]
  simp only [G.rk_cut_cell]
  simp only [FlagChain.hi,FlagChain.lo,m,gap]
  ring

namespace Click
variable {G} (h : Click R p q i l)
include h

lemma tick_charge (c : G.Cell i) (u) :
    (tick G.cut p i l R c.val).charge u =
      G.charge p u - l * bonus G c u + R * rk u := by
  rw [tick,CutTilt.charge_cons,Real.coe_toNNReal _ h.pos.le,
    ← sub_add_cancel ((pulses G.cut (shared p i l) R).charge u) (R*rk u),
    ← pulse_charge G h.ascend_shared,charge_shared,bonus,gap,gap]
  ring

variable (G)

lemma ticking (r : ℝ) :
    G.pressure d (shift p r) = hm d (R-r) (tick G.cut p i l R (G.lo i)) ∧
    G.pressure d (shift q r) = hm d (R-r) (tick G.cut p i l R (G.hi i)) := by
  constructor
  · refine pressure_hm _ _ (fun u => ?_)
    have c := h.tick_charge (⊥ : G.Cell i) u
    rw [bonus,RankIcc.val_bot] at c
    rw [c,charge_shift]; ring
  · refine pressure_hm _ _ (fun u => ?_)
    have c := h.tick_charge (⊤ : G.Cell i) u
    rw [RankIcc.val_top,h.charge] at c
    rw [c,charge_shift]; ring

lemma mark_price (c : G.Cell i) (u) (hu : d u ≠ ⊥) :
    (d u).toReal - G.charge p u + l * bonus G c u ≤ hm d R (tick G.cut p i l R c.val) := by
  rw [← EReal.coe_le_coe_iff,hm]
  refine le_trans ?_ (Degree.reward_le_capacity _ _ (le_top (a := u)))
  rw [d.add_charges_reward,h.tick_charge c,Degree.reward,
    ← d.coe_of_ne_bot hu]
  simp only [EReal.toReal_coe,← EReal.coe_add,EReal.coe_le_coe_iff]
  exact le_of_eq (by ring)

end Click
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
