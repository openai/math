module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ParlorBasic
public import OAI.NumberTheory.Langlands.RankedInterval

/-!
# Entrance to a carrier
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

/-- Identify L with an initial interval of Q. -/
structure Gate (L Q : Type) [CompleteLattice L] [Ranked L]
    [CompleteLattice Q] [Ranked Q] where
  up : L → Q
  dn : Q → L
  bot : up ⊥ = ⊥
  meet (u v) : up (u ⊓ v) = up u ⊓ up v
  rank (u) : rk (up u) = rk u
  ret {u} : u ≤ up ⊤ → up (dn u) = u

namespace Gate

open scoped NNReal
variable {L Q : Type} [CompleteLattice L] [Ranked L] [CompleteLattice Q] [Ranked Q]
    (g : Gate L Q)
variable {d : Degree Q} {a : Degree L} {k : ℝ≥0} {t : ℝ}

lemma gap_up (u v) : gap (g.up u) (g.up v) = gap u v := by
  rw [gap,← g.meet,g.rank,g.rank]; rfl

lemma le {u v} : g.up u ≤ g.up v ↔ u ≤ v := by
  rw [← gap_eq_zero, g.gap_up,gap_eq_zero]

lemma inj : Function.Injective g.up :=
  fun _ _ e => le_antisymm (g.le.mp e.le) (g.le.mp e.ge)

lemma dist (u v) : rdist (g.up u) (g.up v) = rdist u v := by
  simp [rdist,g.gap_up]

lemma dn_top : g.dn (g.up ⊤) = ⊤ := g.inj (g.ret le_rfl)

lemma dn_bot : g.dn ⊥ = ⊥ := g.inj ((g.ret bot_le).trans g.bot.symm)

lemma dn_mono {u v} (e : u ≤ v) (h : v ≤ g.up ⊤) : g.dn u ≤ g.dn v := by
  rwa [← g.le,g.ret h,g.ret (e.trans h)]

def head [CutOK Q] (x : Q) : Gate (RankIcc (bot_le (a := x))) Q where
  up := RankIcc.val
  dn := RankIcc.cut _
  bot := rfl
  meet _ _ := rfl
  rank _ := by rw [RankIcc.rk_eq,rk_bot,sub_zero]
  ret h := by rw [RankIcc.val_cut,sup_bot_eq]; exact inf_eq_left.mpr h

private lemma charge (J : CutTilt Q) (h : J.Uses (· ≤ g.up ⊤)) (u : L) :
    (J.refMap g.dn).charge u = J.charge (g.up u) := by
  induction J with
  | nil => rfl
  | cons z J ih =>
    rw [CutTilt.uses_cons] at h
    rw [CutTilt.refMap_cons,CutTilt.charge_cons,CutTilt.charge_cons,ih h.2]
    dsimp; rw [← g.gap_up,g.ret h.1]

variable [CutOK Q]

private lemma saturate {c : Q} (h : d.capacity ⊤ t = d.capacity c t) (J : CutTilt Q) :
    (d + J.charges).capacity ⊤ t = (d + J.charges).capacity c t := by
  refine le_antisymm ?_ (Degree.capacity_mono _ le_top _)
  rw [← add_le_add_iff_left (d.capacity c t)]
  conv_rhs => rw [← h]
  refine Degree.capacity_add_le_of_forall _ _ (fun x hx y _ => ?_)
  rw [EReal.coe_add]
  refine le_trans ?_ (add_le_add (d.reward_le_capacity t (le_top (a := x ⊔ y)))
    (Degree.reward_le_capacity _ t ((inf_le_left (b := y)).trans hx)))
  have m : J.charge (x ⊓ y) ≤ J.charge y := by
    rw [← sub_nonpos]; simpa [gap_eq_zero.mpr (inf_le_right (a := x) (b := y))] using J.charge_sub_le (x ⊓ y) y
  rw [d.add_charges_reward,d.add_charges_reward,← add_assoc,← add_assoc]
  exact add_le_add (d.reward_supermod t x y) (EReal.coe_le_coe_iff.mpr (neg_le_neg m))

lemma fee [CutOK L] (e : ∀ u, a u = d (g.up u))
    (h : hm d t [(k,g.up ⊤)] = d.capacity (g.up ⊤) t)
    (J : CutTilt Q) (hj : J.Uses (· ≤ g.up ⊤)) :
    hm d t ((k,g.up ⊤)::J) = hm a t (J.refMap g.dn) := by
  rw [hm,d.add_charges_penalize,CutTilt.charges_nil,add_zero] at h
  have h := h.trans (d.capacity_penalize_of_le le_rfl k t).symm
  rw [hm,d.add_charges_penalize,Degree.penalize,add_right_comm,
    ← Degree.penalize,saturate h,Degree.penalize,add_right_comm,← Degree.penalize,
    Degree.capacity_penalize_of_le _ le_rfl, hm]
  have eq (u) : (a + (J.refMap g.dn).charges).reward t u =
      (d+J.charges).reward t (g.up u) := by
    rw [a.add_charges_reward,d.add_charges_reward,g.charge J hj,
      Degree.reward,Degree.reward,e,g.rank]
  refine le_antisymm (Degree.capacity_le _ (fun u hu => ?_)) (Degree.capacity_le _ (fun u hu => ?_))
  · rw [← g.ret hu,← eq]
    exact Degree.reward_le_capacity _ t le_top
  · rw [eq]
    exact Degree.reward_le_capacity _ t (g.le.mpr hu)

end Gate
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
