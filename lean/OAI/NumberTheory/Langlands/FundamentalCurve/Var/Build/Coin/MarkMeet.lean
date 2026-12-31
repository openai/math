module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Flat
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Mark
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Frame.Overlap


/-!
# Badge and extra pins
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Filter Topology
open scoped Analysis.Langlands.Frobenius MatrixVolume.BlockNorm

variable {R : Arith}
open VTape
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R] {t : VTape R G}
variable {T : System t}
variable [Ready t] [Serre.Available.{0}]
variable {A B : Shape} {ι κ : Type}
variable (m n : Machine (palette T))

open Sum Board
variable {J : Type} [Fintype J]

namespace Coin
variable (C : Coin T J)

lemma flat_solo (x) :
    C.badge.solo m x =
      (flat m C.board).eval (bar m.pins inl (inr ∘ inl) ⊓ C.mark (inl x) (inr ∘ inr)) := by
  rw [solo,play,relabel_bar,flat_eval,Rule.relabel_inf,relabel_bar,relabel_mark]
  rfl

lemma scene_side :
    ((scene T).rel m).tensor (⊤ : Sb C.badge.coin) =
      (flat m C.board).eval (bar m.pins inl (inr ∘ inl)) := by
  rw [rel,tensor_left _ C.board,play,relabel_bar,flat_eval,relabel_bar]
  rfl

def mini (x : m.A.pos) : Frame T m.A.pos (m.pins.pos ⊕ J) :=
  Frame.bare (Sum.elim (pins m.pins) (fun j ↦ C.mount j x))

lemma mini_good (x) : (flat m C.board).Good (mini m C x).plan :=
  flat_fit m (Board.Good.pair roots_good (spool_good _)) C.good

lemma mini_eq (x) :
    C.badge.solo m x =
      (flat m C.board).eval
        (curtain (mini m C x).chip inl inr ⊓ C.clasp (inr ∘ inr)) := by
  rw [flat_solo,curtain_split,C.mounted x inl,← inf_assoc]
  rfl

variable (c : Loom (palette T) m.A) (x : m.A.pos)

private lemma take_side :
    (leanRight (m.onTake c)).hom.push ((C.badge.solo m x).tensor ⊤) =
      (flat (m.take c) C.board).eval
        (bar m.pins inl (inr ∘ inl ∘ inl) ⊓ C.mark (inl x) (inr ∘ inr)) := by
  rw [solo,tensor_left _ (spool c),((take_move m c).leanRight C.board).eval,flat_eval]
  simp only [play, Rule.relabel_inf, relabel_bar, relabel_mark]
  rfl

lemma le :
    C.badge.solo (m.take c) x ≤
      (leanRight (m.onTake c)).hom.push ((C.badge.solo m x).tensor ⊤) := by
  rw [take_side,flat_solo]
  apply Board.mono
  refine inf_le_inf ?_ le_rfl
  exact (bar_pair m.pins c _ _).le.trans inf_le_left

lemma mount_off {α : Type} [Fintype α] (j : J) {x y : α} (n : y ≠ x) :
    ((C.mount j x).ray y).wave = 0 := by
  rw [mount,Chip.place_off]
  · rfl
  · exact fun ⟨_,e⟩ ↦ n e.symm

lemma meet (h : ∀ j t, (c.lab j).hook t ≠ x) :
    C.badge.solo (m.take c) x =
      ((scene T).rel (m.take c)).tensor ⊤ ⊓
        (leanRight (m.onTake c)).hom.push ((C.badge.solo m x).tensor ⊤) := by
  let e := (Equiv.sumAssoc m.pins.pos c.pos J).symm
  let F := mini (m.take c) C x
  have away : F.Away e := by
    intro j l k p
    obtain ⟨t,rfl⟩ := pins_support c j k p
    exact C.mount_off l (h j t)
  have os : (C.clasp (inr ∘ inr)).On
      (zone (∅ : Set m.A.pos) (Set.range (e ∘ inr ∘ inr))) :=
    C.clasp_on fun j ↦ ⟨j,rfl⟩
  rw [take_side,C.mounted x inl,scene_side,mini_eq,
    show bar (m.take c).pins _ _ = _ from bar_pair m.pins c inl (inr ∘ inl)]
  exact F.overlap e (mini_good ..) away os

end Coin
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
