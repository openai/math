module

public import OAI.NumberTheory.Langlands.Recording.MatchCost
public import OAI.CategoryTheory.Langlands.AllBasic
import OAI.NumberTheory.Langlands.Recording.CylinderRack
import Mathlib.Order.Extension.Linear

/-! # Upper triangular comparison on copy words -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Recording

open scoped Ac
open Equiv

attribute [local instance_reducible] Room.slot Room.copies

variable {C : Ac.{0}} [Tensor C]
    {S I J : Type} [Finite S] [Finite I] [Finite J]
    (X : S → C) (p : S → Perm I)
    {A : Room I C} (P : ∀ i, BiproData (fun _ : J => A.left i))

namespace Room

open CategoryTheory.Langlands

@[instance_reducible] def wordCopies : BiproData (fun _ : I → J => A.slot) :=
  { (tRight (tAll A.right)).mapBipro (tAllBipro P) with obj := (A.copies P).slot }

def pairIncl (k : I → J) :
    ∀ i j, Mor (A.pair i j) ((A.copies P).pair i j) :=
  fun i j => (P i).incl (k i) ▷ₐ A.right j

def pairProj (k : I → J) :
    ∀ i j, Mor ((A.copies P).pair i j) (A.pair i j) :=
  fun i j => (P i).proj (k i) ▷ₐ A.right j

lemma matched_incl (k : I → J) :
    matched X p (pairIncl P k) = bipro X ◁ₐ (wordCopies P).incl k := by
  unfold pairIncl
  rw [matched_local, tAllMap_aid A.right]
  rfl

lemma matched_proj (k : I → J) :
    matched X p (pairProj P k) = bipro X ◁ₐ (wordCopies P).proj k := by
  unfold pairProj
  rw [matched_local, tAllMap_aid A.right]
  rfl

lemma word_entry (g : (A.copies P).End) (k l : I → J) :
    bipro X ◁ₐ (wordCopies P).incl k ≫ₐ matched X p g ≫ₐ bipro X ◁ₐ (wordCopies P).proj l =
      matched X p (fun i j => pairIncl P k i j ≫ₐ g i j ≫ₐ pairProj P l i j) := by
  rw [matched_seq, matched_seq, matched_incl, matched_proj]

end Room

namespace matchMotion
open Room

variable [Abel C] [Measured C] [TensorMeasured C] [LengthComplete C]
    [LinearOrder J] [Nonempty J] {X}

lemma upper (F : Score (Sb (bipro X))) (h : F.L2)
    {f : A.End} {g : (A.copies P).End}
    (hf : A.Auto f) (hg : (A.copies P).Auto g) (hu : A.Upper P f g) :
    (matchMotion p F).cost A f ≤ (matchMotion p F).cost _ g := by
  rw [cost_eq _ _ hf, cost_eq _ _ hg]
  refine rack_upper (wordCopies P) F
    (inferInstanceAs (LinearOrder (LinearExtension (I → J)))) _ _ ?_ ?_ h
  · intro k l hkl
    obtain ⟨i,hi⟩ : ∃ i, k i < l i := by
      by_contra! he
      exact (toLinearExtension.monotone (show l ≤ k from he)).not_gt hkl
    rw [iso_hom, word_entry]
    exact matched_zero X p _ i (fun j => hu.2 i j _ _ hi)
  · intro k
    rw [iso_hom, word_entry, iso_hom]
    exact congrArg (matched X p) (funext fun i => funext fun j => hu.1 i j _)

end matchMotion
end OAI.NumberTheory.Langlands.Recording
