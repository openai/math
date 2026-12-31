module

import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.PairCut
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Spectrum
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Move.Settle
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Greatest
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Repaid

/-!
# Stationary optimizer at supported level
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {x : I} {y : J} {X Y : B.R.N}
    (m : Move T x y)

variable (L : T.Level)
    {e : T.Active y} [e.Valid] (d : e.Diagonal) [d.Good]
    {ι : Type} (l : ι → Pattern T x) (hl : ∀ i, (l i).At L)
    (E : LineExpr ι X)

namespace Move

def patch (e : T.Active y) (X : B.R.N) : Set (e.F.bundle X).Cut :=
  {q | ∃ p, (T.stages (fun _ => L)).mem p ∧ e.cut (m.emb p) = q}

variable [Spectrum T]

include hl

omit [Finite I] in
private theorem quiet_d {u} (h : m.Quiet L u) (q : (T.prod J).pred X) :
    (express d (m.pat ∘ l) E).d (e.cut (T.act u q)) =
      (express d (m.pat ∘ l) E).d (e.cut q) := by
  have g := refracts d d (motion u) (m.pat ∘ l) E q
  have a : (motion (x := y) u).pat ∘ m.pat ∘ l = m.pat ∘ l :=
    funext (fun i => (m.pat_seq ..).symm.trans (h.like.pat (hl i)))
  rw [a,emb_motion,show (motion (x := y) u).factor = 1 from h.scale,
    EReal.coe_one,one_mul] at g
  exact g

theorem repaid [T.ProductLaws] [e.R.Coherent] :
    Repaid (express d (m.pat ∘ l) E).rep (m.patch L e X) := by
  intro K hK t
  have hu : K.Uses (· ∈ Set.range e.cut) := by
    intro a ha
    obtain ⟨_, _, e⟩ := hK a ha
    exact ⟨_,e⟩
  obtain ⟨_, ⟨q,rfl⟩, eq, ge⟩ := greatest _ (spectral d _ E) K hu t
  refine ⟨_, ?_, eq⟩
  suffices ∀ u, m.Quiet L u → T.act u q = q by
    obtain ⟨p,hp,rfl⟩ := settle q this
    exact ⟨_,hp,rfl⟩
  intro u hu
  refine eq_of_le_of_rk_ge (e.emb.app_le_app.mp (ge (e.cut (T.act u q)) ?_)) ((T.act u).rk_app _).ge
  rw [Bundle.payoff,Bundle.payoff,← Form.d,quiet_d m L d l hl E hu,
    e.rk_cut,e.rk_cut,(T.act u).rk_app]
  refine congrArg (fun z : ℝ => _ + (z : EReal) - _) (congrArg List.sum
    (List.map_congr_left (fun a ha => ?_)))
  obtain ⟨p,hp,k⟩ := hK a ha
  rw [← k, ← e.cut_inf, ← e.cut_inf,e.rk_cut,e.rk_cut]
  conv_lhs => rw [← hu.fix hp, ← (T.act u).app_inf,(T.act u).rk_app]

end Move
end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
