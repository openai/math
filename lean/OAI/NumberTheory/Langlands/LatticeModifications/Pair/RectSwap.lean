module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.RectApprox
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cross
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cylinder
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Swapping rectangular masks
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open CategoryTheory.Langlands

open scoped Ac

variable {S : Ac} [Tensor S] [Abel S] {X Y X' Y' : S}

lemma braid_push_push (f : Mor X X') (g : Mor Y Y') (U) :
    (tBraid X' Y').hom.push ((f ⊗ₐ g).push U) =
      (g ⊗ₐ f).push ((tBraid X Y).hom.push U) := by
  rw [← Mor.seq_push, tBraid_nat, Mor.seq_push]

lemma braid_push_pull (f : Mor X X') (g : Mor Y Y') (U) :
    (tBraid X Y).hom.push ((f ⊗ₐ g).pull U) =
      (g ⊗ₐ f).pull ((tBraid X' Y').hom.push U) := by
  apply (tBraid X Y).hom_epic.pull_injective
  rw [(tBraid ..).hom_monic.pull_push, ← Mor.seq_pull, ← tBraid_nat,
    Mor.seq_pull, (tBraid ..).hom_monic.pull_push]

lemma Rect.swap {U : Sb (X ⊗ₒ Y)} (h : Rect U) : Rect ((tBraid X Y).hom.push U) := by
  induction h with
  | bot => rw [Mor.push_bot]; exact .bot
  | top => rw [Mor.push_top, (tBraid ..).hom_epic.range]; exact .top
  | inf _ _ a b => rw [(tBraid ..).hom_monic.push_inf]; exact .inf a b
  | sup _ _ a b => rw [Mor.push_sup]; exact .sup a b
  | pull _ _ _ a => rw [braid_push_pull]; exact .pull _ _ a
  | push _ _ _ a => rw [braid_push_push]; exact .push _ _ a

lemma braid_left_sub (A : S) (U : Sb X) :
    (tBraid A X).hom.push ((tLeft A).sub U) = (tRight A).sub U :=
  AI.push_sub (F := tLeft A) (G := tRight A)
    ⟨tBraid A, fun _ => tBraid_nat _ _⟩ U

omit [Abel S] in
private lemma rotate (A X Y : S) :
    (tAssoc A X Y).hom ≫ₐ A ◁ₐ (tBraid X Y).hom ≫ₐ (cross A Y X).hom =
      (tBraid (A ⊗ₒ X) Y).hom := by
  apply (tBraid Y (A ⊗ₒ X)).hom_isIso.cancel_left.mp
  rw [← Mor.seq_assoc, ← cross_braid, Mor.seq_assoc, ← Mor.seq_assoc (A ◁ₐ _), ← wl_seq,
    tSymmetry, tMap_aid, Mor.aid_seq, cross_cross, tSymmetry]

variable [TensorExact S]

lemma right_swap (A : S) (U : Sb (X ⊗ₒ Y)) :
    padR A ((tBraid X Y).hom.push U) =
      (Y ◁ₐ (tBraid A X).hom).push ((tBraid _ _).hom.push (padL A U)) := by
  unfold padR
  rw [← braid_left_sub, left_push, ← Mor.seq_push (tBraid A _).hom, ← cross_braid,
    Mor.seq_push]
  congr 1
  rw [← rotate, Mor.seq_push, padL, (tAssoc ..).hom_epic.push_pull, Mor.seq_push]


lemma left_swap (A : S) (U : Sb (X ⊗ₒ Y)) :
    padL A ((tBraid X Y).hom.push U) =
      ((tBraid A Y).hom ▷ₐ X).pull ((tBraid _ _).hom.push (padR A U)) := by
  have e := right_swap A ((tBraid X Y).hom.push U)
  rw [← Mor.seq_push, tSymmetry, Mor.aid_push] at e
  have mono : ((tBraid A Y).hom ▷ₐ X).Monic := ((tRight X).iso _).hom_monic
  rw [e, braid_push_push, ← Mor.seq_push _ (tBraid _ _).hom, tSymmetry, Mor.aid_push, mono.pull_push]

variable [Measured S] {U : Sb (X ⊗ₒ Y)} {d : ℝ}

omit [TensorExact S] in
lemma RectNear.swap (h : RectNear U d) : RectNear ((tBraid X Y).hom.push U) d := by
  obtain ⟨V,hv,e⟩ := h
  exact ⟨_, hv.swap, by rwa [dist_push_iso]⟩

lemma RectPair.swap {A B : S} (h : RectPair A B U d) :
    RectPair B A ((tBraid X Y).hom.push U) d := by
  rw [RectPair, left_swap, padR_pull, right_swap, ← pad_comm]
  exact (RectNear.push (RectNear.swap h) _ _).pull _ _

lemma RectApprox.swap (h : RectApprox U d) : RectApprox ((tBraid X Y).hom.push U) d :=
  fun e he =>
    let ⟨A, B, a, b, w⟩ := h e he
    ⟨B, A, b, a, RectPair.swap w⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
