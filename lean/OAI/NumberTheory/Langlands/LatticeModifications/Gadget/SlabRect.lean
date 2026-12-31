module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gadget.SlabBasic
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Rectangles with addition of depths
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gadget

open CategoryTheory.Langlands
open scoped Ac

variable {N : Ac} [Tensor N] {X Y Z : N}
variable {C : Ac} [Abel C] [Measured C] [TauDepth C] [SemTensor C] [ProfileTensor C]
variable (G : Gadget N C)

@[expose] noncomputable
def shift (s : ℝ) (A : G.c.Cut X) : G.c.Cut X :=
  (tau s (G.c.ev X)).push A

lemma shift_sup (s) (A B : G.c.Cut X) :
    G.shift s (A ⊔ B) = G.shift s A ⊔ G.shift s B :=
  Mor.push_sup ..

lemma shift_le_iff {s} {A B : G.c.Cut X} :
    G.shift s A ≤ B ↔ A ≤ G.back s B :=
  Mor.push_le_iff

lemma shift_le (s) (A : G.c.Cut X) : G.shift s A ≤ A :=
  G.shift_le_iff.mpr (G.le_back ..)

lemma shift_mono (s) : Monotone (G.shift (X := X) s) :=
  Mor.push_mono _

lemma shift_zero (A : G.c.Cut X) : G.shift 0 A = A := by simp [shift]

lemma shift_top (s) (X : N) :
    G.shift s (⊤ : G.c.Cut X) = G.floor s X := by
  rw [shift, Mor.push_top, tau_range]; rfl

lemma shift_add {s t} (hs : 0 ≤ s) (ht : 0 ≤ t) (A : G.c.Cut X) :
    G.shift (s+t) A = G.shift t (G.shift s A) := by
  rw [shift, tau_add hs ht, Mor.seq_push]; rfl

lemma shift_map (s) (A : G.c.Cut X) (f : Mor X Y) :
    G.shift s (G.c.map f A) = G.c.map f (G.shift s A) := by
  unfold shift Palet.map
  rw [← Mor.seq_push, ← tau_nat, Mor.seq_push]

private lemma tau_left (s) (U V : C) :
    tau s (U ⊗ₒ V) = tau s U ▷ₐ V := by
  apply (tBraid U V).hom_isIso.cancel_right.mp
  rw [tau_nat, tBraid_nat, ProfileTensor.tau_tensor]

lemma shift_rect_left (s) (A : G.c.Cut X) (B : G.c.Cut Y) :
    G.shift s (G.rect A B) = G.rect (G.shift s A) B := by
  unfold shift rect rectangle
  rw [← Mor.seq_push, ← tau_nat, Mor.seq_push, tau_left, Sb.push_tensor, Mor.aid_push]

lemma shift_rect_right (s) (A : G.c.Cut X) (B : G.c.Cut Y) :
    G.shift s (G.rect A B) = G.rect A (G.shift s B) := by
  unfold shift rect rectangle
  rw [← Mor.seq_push, ← tau_nat, Mor.seq_push, ProfileTensor.tau_tensor,
      Sb.push_tensor, Mor.aid_push]

lemma shift_wr (s) (A : G.c.Cut X) (Y : N) :
    G.shift s (G.c.wr A Y) = G.c.wr (G.shift s A) Y :=
  G.shift_rect_left ..

lemma wr_floor (h) (X Y : N) :
    G.c.wr (G.floor h X) Y = G.floor h (X ⊗ₒ Y) := by
  rw [← G.shift_top, ← G.shift_wr, G.c.wr_top, G.shift_top]

lemma rect_top_floor (h) (X Y : N) :
    G.rect (⊤ : G.c.Cut X) (G.floor h Y) = G.floor h (X ⊗ₒ Y) := by
  rw [← G.shift_top, ← G.shift_rect_right, G.rect_top_top, G.shift_top]

lemma rect_slab {s t} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h) (A : G.c.Cut X) (B : G.c.Cut Y) :
    G.rect (G.slab h s A) (G.slab h t B) ≤ G.slab h (s+t) (G.rect A B) := by
  unfold slab
  rw [G.sup_rect, G.rect_sup]
  refine sup_le (sup_le (le_sup_of_le_left ?_) (le_sup_of_le_right ?_))
    (le_sup_of_le_right ?_)
  · apply G.shift_le_iff.mp
    rw [G.shift_add hs ht, G.shift_rect_left s, G.shift_rect_right]
    exact G.rect_mono (G.shift_le_iff.mpr le_rfl) (G.shift_le_iff.mpr le_rfl)
  · rw [← G.rect_top_floor]; exact G.rect_mono le_top le_rfl
  · rw [← G.wr_floor, G.wr_eq]; exact G.rect_mono le_rfl le_top

variable {G}

lemma Block.slab {s t} (hs : 0 ≤ s) (ht : 0 ≤ t)
    {f : Mor (X ⊗ₒ Y) Z} {D E}
    {U : G.c.Cut (X ⊗ₒ D)} {P : G.c.Cut (Y ⊗ₒ E)}
    {V : G.c.Cut (Z ⊗ₒ (D ⊗ₒ E))}
    (hb : G.Block U P f V) (h) :
    G.Block (G.slab h s U) (G.slab h t P) f (G.slab h (s+t) V) :=
  (G.leads_slab hb ..).mono (G.rect_slab hs ht ..) le_rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Gadget
