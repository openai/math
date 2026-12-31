module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Footprint
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Board.Good


/-!
# Exits preserve meets on passive rows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Ctx Emb

variable {R : Arith} {x y : Ctx R.Bundle}

open VTape
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R] {t : VTape R G}
variable [Ready t] {ι κ ν τ : Type}
variable {I : Type} [Serre.Available.{0}] {U : UFrame I}
variable {W X Y Z : World R U}
variable {d : I → Deck t}

omit [Serre.Available] in
lemma Wiring.distribute {L : Type} [Lattice L] [BoundedOrder L] [IsModularLattice L]
    (w : Wiring L ι) {S : Set ι} {a b k : L} (onA : w.on_ S a) (onB : w.on_ S b)
    (onK : w.on_ Sᶜ k) :
    a ⊓ b ⊔ k = (a ⊔ k) ⊓ (b ⊔ k) := by
  refine (le_inf (sup_le_sup_right inf_le_left _) (sup_le_sup_right inf_le_right _)).antisymm ?_
  rw [sup_comm a k, sup_inf_assoc_of_le _ le_sup_right]
  have h : a ⊓ (b ⊔ k) ≤ b ⊔ a ⊓ k := calc
    _ ≤ (b ⊔ k) ⊓ (b ⊔ a) := le_inf inf_le_right (inf_le_left.trans le_sup_right)
    _ = b ⊔ (b ⊔ a) ⊓ k := by rw [sup_inf_assoc_of_le _ le_sup_left, inf_comm]
    _ ≤ _ := sup_le le_sup_left (w.sep onB onA onK)
  refine sup_le le_sup_right ((le_inf inf_le_left h).trans ?_)
  rw [← inf_sup_assoc_of_le _ inf_le_left]
  exact sup_le_sup_left inf_le_right _

namespace Board

variable [Fintype ι] {a : I → ι → Layout} {p : Board d ι X} {S : Set ι}

def Free (a : I → ι → Layout) (S : Set ι) :=
  ∀ i j, j ∈ S → (a i j).full = none

namespace Good
variable (g : p.Good a) (onS : Free a S)
include g onS

lemma away (i : I) :
    (g.fit i).wire.on_ Sᶜ (p.paper.tick i).pay.ker := by
  rw [g.ker, (g.fit i).tickets]
  apply (g.fit i).wire.sups
  intro j _
  by_cases m : j.1 ∈ S
  · rw [bare, Layout.all, onS i j.1 m, Tile.kern_none]
    exact (g.fit i).wire.bot
  · exact (g.fit i).separate.on_kern m _

lemma eval_inf {u v : Rule d ι} (h : u.On S) (l : v.On S) :
    p.eval (u ⊓ v) = p.eval u ⊓ p.eval v := by
  refine Track.eq (p.shows _) (Track.inf (p.shows _) (p.shows _))
    (Filter.Eventually.of_forall fun i ↦ (p.paper.tick i).ep.pull_injective ?_)
  rw [Mor.pull_push, Mor.pull_inf, Mor.pull_push, Mor.pull_push]
  exact (g.fit i).wire.distribute (h i (g.fit i)) (l i (g.fit i)) (g.away onS i)

lemma eval_infs (J : Finset ν) {u : ν → Rule d ι} (h : ∀ j, (u j).On S) :
    p.eval (J.inf u) = J.inf (fun j ↦ p.eval (u j)) := by
  classical
  induction J using Finset.induction with
  | empty => simp [Board.top]
  | insert i _ _ ih =>
    rw [Finset.inf_insert, g.eval_inf onS (h i) (.infs fun _ _ ↦ h _), ih,
      Finset.inf_insert]

end Good
end Board
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
