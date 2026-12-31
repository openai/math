module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Rect
public import OAI.CategoryTheory.Langlands.TensorScaling
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cylinder
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Length.SbDist

/-!
# Rectangles and the two padding operations
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open CategoryTheory.Langlands

open scoped Ac

variable {S : Ac} [Abel S] {X X' Y Y' B : S}


section
variable [Measured S]

lemma dist_push_iso (e : IsoA X Y) (U V : Sb X) :
    (len S).sbDist (e.hom.push U) (e.hom.push V) = (len S).sbDist U V :=
  le_antisymm ((len S).sbDist_push ..) (by
    simpa only [e.hom_monic.pull_push] using
      (len S).sbDist_pull e.hom (e.hom.push U) (e.hom.push V))

lemma dist_pull_iso (e : IsoA X Y) (U V : Sb Y) :
    (len S).sbDist (e.hom.pull U) (e.hom.pull V) = (len S).sbDist U V := by
  rw [← dist_push_iso e, e.hom_epic.push_pull, e.hom_epic.push_pull]

end


variable [Tensor S]

lemma padL_bot (A X Y : S) : padL A (⊥ : Sb (X ⊗ₒ Y)) = ⊥ := by
  rw [padL, AF.sub_bot, Mor.pull_bot, IsoA.hom_monic _ |>.ker]

lemma padL_top (A X Y : S) : padL A (⊤ : Sb (X ⊗ₒ Y)) = ⊤ := by
  rw [padL, AF.sub_top, Mor.pull_top]

lemma padR_bot (A X Y : S) : padR A (⊥ : Sb (X ⊗ₒ Y)) = ⊥ := by
  rw [padR, AF.sub_bot, Mor.push_bot]

lemma padR_top (A X Y : S) : padR A (⊤ : Sb (X ⊗ₒ Y)) = ⊤ := by
  rw [padR, AF.sub_top, Mor.push_top, IsoA.hom_epic _ |>.range]


section
variable [Measured S] [TensorMeasured S]

lemma padL_dist (A : S) (U V : Sb (X ⊗ₒ Y)) :
    (len S).sbDist (padL A U) (padL A V) = len S A * (len S).sbDist U V := by
  rw [padL, padL, dist_pull_iso, (tLeft_scales A).sbDist_mul]

lemma padR_dist (A : S) (U V : Sb (X ⊗ₒ Y)) :
    (len S).sbDist (padR A U) (padR A V) = len S A * (len S).sbDist U V := by
  rw [padR, padR, dist_push_iso, (tRight_scales A).sbDist_mul]

end

variable [TensorExact S]

lemma padL_inf (A : S) (U V : Sb (X ⊗ₒ Y)) :
    padL A (U ⊓ V) = padL A U ⊓ padL A V := by
  unfold padL
  rw [(tLeft_exact A).sub_inf, Mor.pull_inf]

lemma padL_sup (A : S) (U V : Sb (X ⊗ₒ Y)) :
    padL A (U ⊔ V) = padL A U ⊔ padL A V := by
  unfold padL
  rw [(tLeft_exact A).sub_sup, IsoA.hom_epic _ |>.pull_sup]

lemma padL_pull (A : S) (f : Mor X X') (g : Mor Y Y') (U) :
    padL A ((f ⊗ₐ g).pull U) = ((A ◁ₐ f) ⊗ₐ g).pull (padL A U) := by
  unfold padL
  rw [left_pull, ← Mor.seq_pull, ← tAssoc_nat, Mor.seq_pull]

lemma padL_push (A : S) (f : Mor X X') (g : Mor Y Y') (U) :
    padL A ((f ⊗ₐ g).push U) = ((A ◁ₐ f) ⊗ₐ g).push (padL A U) := by
  unfold padL
  apply (tAssoc A X' Y').hom_monic.push_injective
  rw [(tAssoc ..).hom_epic.push_pull, left_push, ← Mor.seq_push, tAssoc_nat,
    Mor.seq_push, (tAssoc ..).hom_epic.push_pull]

lemma padR_inf (A : S) (U V : Sb (X ⊗ₒ Y)) :
    padR A (U ⊓ V) = padR A U ⊓ padR A V := by
  unfold padR
  rw [(tRight_exact A).sub_inf, IsoA.hom_monic _ |>.push_inf]

lemma padR_sup (A : S) (U V : Sb (X ⊗ₒ Y)) :
    padR A (U ⊔ V) = padR A U ⊔ padR A V := by
  unfold padR
  rw [(tRight_exact A).sub_sup, Mor.push_sup]

lemma padR_pull (A : S) (f : Mor X X') (g : Mor Y Y') (U) :
    padR A ((f ⊗ₐ g).pull U) = (f ⊗ₐ (g ▷ₐ A)).pull (padR A U) := by
  unfold padR
  apply (tAssoc X Y A).hom_epic.pull_injective
  rw [(tAssoc ..).hom_monic.pull_push, ← Mor.seq_pull, ← tAssoc_nat,
    Mor.seq_pull, (tAssoc ..).hom_monic.pull_push, right_pull]

lemma padR_push (A : S) (f : Mor X X') (g : Mor Y Y') (U) :
    padR A ((f ⊗ₐ g).push U) = (f ⊗ₐ (g ▷ₐ A)).push (padR A U) := by
  unfold padR
  rw [right_push, ← Mor.seq_push, tAssoc_nat, Mor.seq_push]

lemma Rect.padL {U : Sb (X ⊗ₒ Y)} (h : Rect U) (A : S) : Rect (padL A U) := by
  induction h with
  | bot => rw [padL_bot]; exact .bot
  | top => rw [padL_top]; exact .top
  | inf _ _ hu hv => rw [padL_inf]; exact .inf hu hv
  | sup _ _ hu hv => rw [padL_sup]; exact .sup hu hv
  | pull _ _ _ hu => rw [padL_pull]; exact .pull _ _ hu
  | push _ _ _ hu => rw [padL_push]; exact .push _ _ hu

lemma Rect.padR {U : Sb (X ⊗ₒ Y)} (h : Rect U) (A : S) : Rect (padR A U) := by
  induction h with
  | bot => rw [padR_bot]; exact .bot
  | top => rw [padR_top]; exact .top
  | inf _ _ hu hv => rw [padR_inf]; exact .inf hu hv
  | sup _ _ hu hv => rw [padR_sup]; exact .sup hu hv
  | pull _ _ _ hu => rw [padR_pull]; exact .pull _ _ hu
  | push _ _ _ hu => rw [padR_push]; exact .push _ _ hu

lemma padL_assoc (A B : S) (U : Sb (X ⊗ₒ Y)) :
    padL (A ⊗ₒ B) U =
      ((tAssoc A B X).hom ▷ₐ Y).pull (padL A (padL B U)) := by
  unfold padL
  rw [left_pull, ← Mor.seq_pull (tAssoc A _ Y).hom, ← Mor.seq_pull, tPentagon, Mor.seq_pull,
    assoc_sub_r]

lemma padR_assoc (A B : S) (U : Sb (X ⊗ₒ Y)) :
    padR (A ⊗ₒ B) U =
      (X ◁ₐ (tAssoc Y A B).hom).push (padR B (padR A U)) := by
  unfold padR
  rw [right_push, ← Mor.seq_push (tAssoc X _ B).hom, ← Mor.seq_push, tPentagon, Mor.seq_push,
    ← assoc_sub_l, (tAssoc ..).hom_epic.push_pull]

lemma iso_pull_left (U : Sb X) (e : IsoA Y B) :
    (e.hom ▷ₐ X).pull ((tLeft B).sub U) = (tLeft Y).sub U := by
  obtain ⟨_, f, rfl⟩ := U.exists_range
  rw [left_range, left_range]
  exact square_pull_range ((tRight _).iso e) ((tRight _).iso e)
    ((wl_seq_wr _ _).trans (wr_seq_wl _ _).symm)

lemma padL_iso {A B : S} (e : IsoA A B) (U : Sb (X ⊗ₒ Y)) :
    ((e.hom ▷ₐ X) ▷ₐ Y).pull (padL B U) = padL A U := by
  unfold padL
  rw [← Mor.seq_pull, tAssoc_nat, tMap_aid, Mor.seq_pull, iso_pull_left]

lemma padR_iso {A B : S} (e : IsoA A B) (U : Sb (X ⊗ₒ Y)) :
    (X ◁ₐ (Y ◁ₐ e.hom)).pull (padR B U) = padR A U := by
  unfold padR
  apply (tAssoc X Y A).hom_epic.pull_injective
  rw [← Mor.seq_pull, ← tAssoc_nat, tMap_aid, Mor.seq_pull,
    (tAssoc ..).hom_monic.pull_push, (tAssoc ..).hom_monic.pull_push, iso_pull_spectator]

lemma pad_comm (A B : S) (U : Sb (X ⊗ₒ Y)) :
    padR B (padL A U) = padL A (padR B U) := by
  unfold padL padR
  apply (tAssoc (A ⊗ₒ X) Y B).hom_epic.pull_injective
  have mo : (A ◁ₐ (tAssoc X Y B).hom).Monic := ((tLeft A).iso _).hom_monic
  rw [(tAssoc ..).hom_monic.pull_push, ← Mor.seq_pull, ← tPentagon, Mor.seq_pull,
    Mor.seq_pull, left_push, mo.pull_push, assoc_sub_m, right_pull]

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
