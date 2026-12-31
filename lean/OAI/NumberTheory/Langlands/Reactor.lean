module

public import OAI.NumberTheory.Langlands.Beats
public import OAI.NumberTheory.Langlands.Drive
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Escrow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveSun
public import OAI.NumberTheory.Langlands.Base.Regular
import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-! # Posted stages -/

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Arith Search

lemma Base.coprimeFinite (B : Base) [B.Regular] (F : LField) :
    Pairwise (fun v w : FinPlace F => (B.place _ v.toPlace).Coprime (B.place _ w.toPlace)) :=
  fun _ _ h => Base.Regular.coprime _ fun e => h (Place.finite.inj e)

namespace ArithmeticIntersections.First.Machine

variable [HaveSun] {o : OrdFrame} {T : PlaceTower}
    (M : Machine o T) (B : Base) [Full B.R] (X : o.plan.rows)

structure Reactor (Λ : ℝ) (A : Row B.R.B) (H : Score (Sb (M.gen X)) → Score A.bdl.Cut) :
    Prop where
  core : BasicCompartment Λ ((M.ar 0).degree X) A.bdl.degree H
  line (k) (v : FinPlace (T.K k)) (P : (M.ar k).Room (M.shift k) v X) :
    ∃ t, LocalCompartmentPlus Λ ((M.ar k).degree X) A.bdl.degree H v.toPlace.weight P.prism
      ((B.place _ v.toPlace).canSpec.prismSystem A) t

def Active : Prop :=
  ∀ Λ, 0 < Λ → ∃ A H, M.Reactor B X Λ A H

namespace Reactor

variable {M B X} {Λ} {A} {H} (r : M.Reactor B X Λ A H)

include r

lemma motor [Win.RoomAPI] [HeatResults] [B.Regular] (h : ThresholdRule) :
    M.Motor Λ H (fun u => -A.bdl.d u) := by
  apply M.drive h r.core
  intro k
  have hb := withBonus A (B.coprimeFinite (T.K k)) (fun v => (B.place _ v.toPlace).canSpec)
  simp_rw [Base.Regular.weight] at hb
  refine ⟨_, hb, fun v => ?_⟩
  obtain ⟨_,hl⟩ := r.line k v ((M.ar k).rooms (M.shift k) v X)
  have := BTMetric.rankCC ((B.place _ v.toPlace).Total A)
  exact ⟨_,fun _ _ _ _ => HeatResults.paid hl.toLocalCompartment⟩

lemma neutral : A.bdl.Neutral := by
  have ht : A.bdl.d ⊤ = 0 := r.core.target.2
  rw [Bundle.d_top,EReal.coe_eq_zero] at ht
  exact ⟨ht,r.core.target.1⟩

lemma budget [B.Regular] : IsBudget (fun u => -A.bdl.d u) := by
  apply (withBonus A (B.coprimeFinite (T.K 0)) (fun v => (B.place _ v.toPlace).canSpec)).budget
  · exact fun u => EReal.neg_nonneg.mpr (r.core.target.1 u)
  · simp

end Reactor
end ArithmeticIntersections.First.Machine
end OAI.NumberTheory.Langlands
