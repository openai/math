module

public import OAI.NumberTheory.Langlands.WireSys.ArithModel.Optimal
public import OAI.NumberTheory.Langlands.Degree.OptCharges

/-!
# Optimizer-closed subsets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Arith

theorem CutTilt.exists_refMap_of_range {α β : Type*} (f : α → β)
    (J : CutTilt β) (hJ : J.Uses (· ∈ Set.range f)) :
    ∃ I : CutTilt α, I.refMap f = J := by
  induction J with
  | nil => exact ⟨[], rfl⟩
  | cons a J ih =>
    obtain ⟨I, rfl⟩ := ih (fun p hp => hJ p (.tail _ hp))
    obtain ⟨x, hx⟩ := hJ a (.head _)
    exact ⟨(a.1,x)::I, List.cons.injEq .. |>.mpr ⟨Prod.ext rfl hx, rfl⟩⟩

namespace ArithmeticIntersections.Arith.Bundle

variable {R : Arith} (A : R.Bundle)

/-- Closed sublattice containing some optimizer for each of its own tilt problems. -/
structure KeepsOpt (s : Set A.Cut) : Prop where
  closed : IsClosed s
  bot : ⊥ ∈ s
  top : ⊤ ∈ s
  sup {a b} : a ∈ s → b ∈ s → a ⊔ b ∈ s
  inf {a b} : a ∈ s → b ∈ s → a ⊓ b ∈ s
  optimum (J : CutTilt A.Cut) (hJ : J.Uses (· ∈ s)) (x : ℝ) :
    ∃ p ∈ s, A.payoff J x p = A.tiltSup J x

variable [R.Coherent]


theorem payoff_charges (J : CutTilt A.Cut) (v) :
    A.payoff J (J.weightSum - v) = (A.degree + J.charges).reward v := by
  rw [Degree.add_charges_reward_eq_degree, ← neg_sub]
  funext p
  simp only [payoff, Degree.reward, Degree.add_apply, CutTilt.degree_apply,
    CutTilt.bonus, inf_comm p, neg_mul, EReal.coe_neg, sub_eq_add_neg, neg_neg]
  rfl

variable {A} {s : Set A.Cut}

namespace KeepsOpt

theorem charged_mem (h : A.KeepsOpt s) {a b : A.Cut}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≤ b) (hd : A.d a ≠ ⊥)
    (J : CutTilt A.Cut) (hJ : J.Uses (· ∈ s)) (v : ℝ) :
    (A.degree + J.charges).topOpt a b v ∈ s ∧
    (A.degree + J.charges).botOpt a b v ∈ s := by
  refine A.degree.charged_mem h.closed (fun _ hx _ => h.inf hx)
    (fun _ hx _ => h.sup hx) ?_ ha hb hab hd J hJ v
  intro I hi y
  obtain ⟨p,hp,he⟩ := h.optimum I hi (I.weightSum - y)
  refine ⟨p,hp,⟨bot_le,le_top⟩,le_antisymm (Degree.reward_le_optVal _ ⟨bot_le,le_top⟩ _) ?_⟩
  refine iSup_le fun q => iSup_le fun _ => ?_
  rw [← payoff_charges, he]
  exact le_iSup (A.payoff I _) q


theorem charged_extremals (h : A.KeepsOpt s) (J : CutTilt A.Cut)
    (hJ : J.Uses (· ∈ s)) (v : ℝ) :
    (A.degree + J.charges).hn.ge v ∈ s ∧
    (A.degree + J.charges).hn.gt v ∈ s := by
  have : A.d ⊥ ≠ ⊥ := (A.degree.bot).trans_ne EReal.zero_ne_bot
  simpa only [Degree.topOpt_univ, Degree.botOpt_univ, neg_neg] using
    h.charged_mem h.bot h.top bot_le this J hJ (-v)

theorem optimum_Icc (h : A.KeepsOpt s) {a b : A.Cut}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≤ b) (hd : A.d a ≠ ⊥)
    (J : CutTilt A.Cut) (hJ : J.Uses (· ∈ s)) (x : ℝ) :
    ∃ p ∈ s, p ∈ Set.Icc a b ∧
      ∀ q ∈ Set.Icc a b, A.payoff J x q ≤ A.payoff J x p := by
  obtain ⟨hp,he⟩ := (A.degree + J.charges).topOpt_mem hab (J.weightSum - x)
  refine ⟨_, (h.charged_mem ha hb hab hd J hJ _).1, hp, fun q hq => ?_⟩
  rw [show A.payoff J x = _ from
    (sub_sub_cancel J.weightSum x) ▸ A.payoff_charges J (J.weightSum - x), he]
  exact Degree.reward_le_optVal _ hq _

end KeepsOpt
end ArithmeticIntersections.Arith.Bundle


namespace WireSys.ArithModel

theorem Regular.keepsOpt {C : Ac.{0}} [Tensor C] {S : WireSys C}
    {M : S.ArithModel} (h : M.Regular) (X : C) :
    (M.bundle X).KeepsOpt (Set.range M.cut) := by
  have := h.coherent
  have := h.complete
  refine ⟨(isometry_iff_dist_eq.mpr M.dist_cut).isClosedEmbedding.isClosed_range,
    ⟨_, M.emb.app_bot⟩, ⟨_, M.emb.app_top⟩, ?_, ?_, ?_⟩
  · rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩; exact ⟨_, M.emb.app_sup _ _⟩
  · rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩; exact ⟨_, M.emb.app_inf _ _⟩
  · intro J hJ x
    obtain ⟨I,rfl⟩ := J.exists_refMap_of_range _ hJ
    exact ⟨_, ⟨_,rfl⟩, ((h.optimized I x).trans (M.tiltSup_optimal I x)).symm⟩

end WireSys.ArithModel
end OAI.NumberTheory.Langlands
