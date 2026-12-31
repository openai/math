module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Court
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Board.Good


/-!
# Shielded boards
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

namespace Board
open Filter
variable {b : Board d (α ⊕ β) X} {a : I → α ⊕ β → Layout}
variable {p : β → α → I → LProfile G}

lemma Good.pile (g : b.Good a) (i : I) :
    (b.paper.tick i).pay.ker = pile (b.row i) (a i) Set.univ := by
  rw [g.ker, (g.fit i).tickets, Build.pile, court_univ]
  rfl

variable (b a p) in
structure Shelter : Prop extends b.Good a where
  shield : ∀ᶠ i in U.f, Shield p (a i) i (d i)

namespace Shelter
variable (h : b.Shelter a p)
include h

lemma safe :
    ∀ᶠ i in U.f, Disjoint (b.paper.tick i).pay.ker (b.raw (wall p) i) := by
  filter_upwards [h.shield] with i g
  rw [h.toGood.pile]
  exact g.secure Set.univ (h.fit i) (b.paper.tick i).clear

open Topology

lemma rank {r : Rule d (α ⊕ β)} (l : r ≤ wall p) :
    Tendsto (fun i ↦ rk (b.raw r i)) U.f (𝓝 (rk (b.eval r))) := by
  apply (Track.rank (b.shows r)).congr'
  filter_upwards [h.safe] with i g
  have k : Disjoint (b.raw r i) _ := g.symm.mono_left (l _ _)
  have eq := (len _).sb_push_add (b.paper.tick i).pay (b.raw r i)
  rw [disjoint_iff.mp k, Length.sb_bot, add_zero] at eq
  exact eq

/-- One more constraint supported on passive vertices (those not paid,
outside the wall supports) intersects exactly after exits. -/
lemma passive {F : Set (α ⊕ β)}
    (off : (wall (d := d) p).On Fᶜ)
    (blank : ∀ i j, Sum.inr j ∈ F → (a i (.inr j)).full = none)
    {r s : Rule d (α ⊕ β)} (l : r ≤ wall p) (os : s.On F) :
    b.eval (r ⊓ s) = b.eval r ⊓ b.eval s := by
  refine Track.eq (b.shows _) (Track.inf (b.shows _) (b.shows _)) ?_
  filter_upwards [h.shield, h.safe] with i g k
  rw [← Mor.push_inf_pull, Mor.pull_push]
  refine congrArg _ ?_
  change b.raw r i ⊓ b.raw s i = _
  refine (inf_le_inf_left _ le_sup_left).antisymm (le_inf inf_le_left ?_)
  have fit := h.fit i
  have onK : fit.wire.on_ Fᶜ (b.paper.tick i).pay.ker := by
    rw [h.toGood.pile]
    exact g.pile_on fit (E := Fᶜ) fun j _ ne mem ↦ ne (blank i j mem)
  exact fit.wire.restore onK (off i fit) k
    (by rw [compl_compl]; exact os i fit)
    (inf_le_left.trans (l _ _)) (inf_le_right.trans (sup_comm ..).le)

lemma passives {F : Set (α ⊕ β)}
    (off : (wall (d := d) p).On Fᶜ)
    (blank : ∀ i j, Sum.inr j ∈ F → (a i (.inr j)).full = none)
    {r : Rule d (α ⊕ β)} (l : r ≤ wall p)
    (J : Finset ι) (s : ι → Rule d (α ⊕ β))
    (os : ∀ j, (s j).On F) :
    b.eval (r ⊓ J.inf s) = b.eval r ⊓ J.inf (fun j ↦ b.eval (s j)) := by
  classical
  induction J using Finset.induction with
  | empty => simp
  | insert i J _ ih =>
    rw [Finset.inf_insert, inf_comm (s i), ← inf_assoc,
      h.passive off blank (inf_le_left.trans l) (os i), ih, inf_assoc, Finset.inf_insert]
    rw [inf_comm (b.eval (s i))]

end Shelter
end Board
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
