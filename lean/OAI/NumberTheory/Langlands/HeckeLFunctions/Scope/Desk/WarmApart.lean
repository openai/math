module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Desk
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Apart
import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Desk.Warm
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.SplitRank
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic

/-!
# Hereditary sharpness for all colors implies hereditary sharpness for the sum
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Desk

open scoped Ac
open FundamentalCurve Shadow

variable {C : Ac.{0}} [Tensor C] {S : Scope C} {k : Type} [Field k]

variable {D : S.Desk k} {n : ℕ} {r : S.Flares n}

open Filter Topology Wires.Frame

private def Pair (D : S.Desk k) (r : S.Flares n) (x y : D.m.Rˣ) : Prop :=
  (D.s r.total).rat x ∧ (D.s r.total).rat y ∧
    ∀ i, (D.F (r.beam i)).Apart (D.s (r.beam i)) x y

namespace Family
variable (h : D.Family r)
include h

private lemma apartRelation :
    (D.F r.total).ApartRelation (D.s r.total) (D.Pair r) where
  sharp := by
    rintro x y ⟨hx,hy,hxy⟩
    have := h.all.play
    have hz : (D.s r.total).rat (x/y : D.m.Rˣ) :=
      (D.s r.total).mul.rat hx (((D.s r.total).unit y).rat hy)
    have tend := tendsto_finsetSum Finset.univ (fun i _ =>
      ((D.F (r.beam i)).apartRelation _).sharp (hxy i))
    rw [Finset.sum_const_zero] at tend
    refine tend.congr fun m => ?_
    rw [h.total ((D.s r.total).rat_pow hx _), h.total ((D.s r.total).rat_pow hy _),
      h.total ((D.s r.total).rat_pow hz _), ← Finset.sum_div, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
  split := by
    intro B _ _ ρ σ τ b u v hρ hf hp
    have := h.all.laws
    have hu := hf.rat h.all.good (hρ u)
    have hv := hf.rat h.all.good (hρ v)
    have step (i) :
        (D.F (r.beam i)).Apart (D.s (r.beam i)) (Units.map σ u) (Units.map σ v) ∧
          (D.F (r.beam i)).Apart (D.s (r.beam i)) (Units.map τ u) (Units.map τ v) := by
      rcases h.forks i (ρ := ρ) (σ := σ) (τ := τ) (.inl hf) with hout|⟨_, rfl, rfl⟩
      · exact ((D.F (r.beam i)).apartRelation _).split
          (fun x => h.rat i (hρ x)) hout (hp.2.2 i)
      · exact ⟨hp.2.2 i, hp.2.2 i⟩
    exact ⟨⟨hu.1, hv.1, fun i => (step i).1⟩, ⟨hu.2, hv.2, fun i => (step i).2⟩⟩

lemma apart {x y : D.m.Rˣ}
    (hx : (D.s r.total).rat x) (hy : (D.s r.total).rat y)
    (hp : ∀ i, (D.F (r.beam i)).Apart (D.s (r.beam i)) x y) :
    (D.F r.total).Apart (D.s r.total) x y :=
  ⟨_, h.apartRelation, hx, hy, hp⟩

end Family

end OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Desk
