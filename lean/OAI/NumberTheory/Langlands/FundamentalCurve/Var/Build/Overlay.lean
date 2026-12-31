module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Parcel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Board.Shelter


/-!
# Parcel overlays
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
variable {α β : Type} [Fintype α] [Fintype β]

omit [Arith.Compatible R] in
lemma Track.infs (s : Finset ν) {f : ν → Sb X} {g : ν → ∀ i, Sb (gen X i)}
    (h : ∀ j, Track (f j) (g j)) :
    Track (s.inf f) (fun i ↦ s.inf (fun j ↦ g j i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.inf_empty]; exact Track.top _
  | insert i _ _ ih => simp only [Finset.inf_insert]; exact (h i).inf ih


namespace Board
open Filter
variable {b : Board d (α ⊕ β) X} {a : I → α ⊕ β → Layout}
variable {p : β → α → I → LProfile G}

variable (g : b.Shelter a p)
variable [Fintype ν] (c : β → Option ν) (Rsvp : ν → Rule d (α ⊕ β))
variable (h : Distinct p c)
variable (os : ∀ l, (Rsvp l).On (zone ∅ (part c (some l))))
include g h os

open Finset

lemma Shelter.overlay [Nonempty ν] :
    b.eval (joint p Rsvp) = univ.inf fun l ↦ b.eval (solo p c Rsvp l) := by
  apply le_antisymm
  · exact Finset.le_inf fun _ _ ↦ b.mono (joint_le _ _ _ _)
  refine Track.le (Track.infs univ (fun j ↦ b.shows _)) (b.shows _) ?_
  filter_upwards [g.shield] with i f
  apply (b.paper.tick i).ep.pull_le_pull.mp
  rw [Mor.pull_push, g.toGood.pile, sup_comm]
  apply saturated h os (g.fit i) (b.paper.tick i).clear f
  intro j
  refine ((b.paper.tick i).pay.pull_mono (Finset.inf_le (mem_univ j))).trans ?_
  rw [Mor.pull_push, g.toGood.pile, sup_comm]
  exact le_rfl

lemma Shelter.overlay_base :
    b.eval (joint p Rsvp) =
      b.eval (fence p (part c none)) ⊓ univ.inf fun l ↦ b.eval (solo p c Rsvp l) := by
  cases isEmpty_or_nonempty ν
  · have e : part c none = Set.univ := by
      apply Set.eq_univ_of_forall
      intro j
      change c j = none
      cases c j with
      | none => rfl
      | some l => exact isEmptyElim l
    rw [e, joint, univ_eq_empty, inf_empty, inf_empty, inf_top_eq, inf_top_eq]
  · rw [← g.overlay c Rsvp h os]
    exact (inf_eq_right.mpr (b.mono
      (inf_le_left.trans (fence_subset _ (Set.subset_univ _))))).symm

end Board
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
