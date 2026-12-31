module

public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts
import Mathlib.Tactic.Linarith

/-!
# Using directed gaps on cuts
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palet
open scoped Ac

variable {N C : Ac} [Tensor N] [Abel C] [Measured C]
  (G : Palet N C) {X Y Z : N}

lemma gap_def (A B : G.Cut X) :
    gap A B = G.size A - G.size (A ⊓ B) := rfl

lemma size_sub_le_gap (A B : G.Cut X) :
    G.size A - G.size B ≤ gap A B :=
  sub_le_sub le_rfl (G.size_mono inf_le_right)

lemma gap_le_dist (A B : G.Cut X) : gap A B ≤ dist A B :=
  gap_le_rdist ..

lemma dist_eq (A B : G.Cut X) : dist A B = gap A B + gap B A := rfl

lemma dist_def (A B : G.Cut X) :
    dist A B = G.size (A ⊔ B) - G.size (A ⊓ B) :=
  rdist_eq ..

lemma gap_join (A B : G.Cut X) :
    gap A B = G.size (A ⊔ B) - G.size B :=
  gap_eq ..

lemma gap_map (f : Mor X Y) (A B : G.Cut X) :
    gap (G.map f A) (G.map f B) ≤ gap A B :=
  Mor.gap_push ..

lemma gap_comap (f : Mor X Y) (A B : G.Cut Y) :
    gap (G.comap f A) (G.comap f B) ≤ gap A B :=
  Mor.gap_pull ..

lemma gap_wr (A B : G.Cut X) (Y : N) :
    gap (G.wr A Y) (G.wr B Y) = gap A B * G.rank Y := by
  rw [G.gap_def, G.gap_def, ← G.wr_inf, G.size_wr, G.size_wr, sub_mul]

lemma cost_gap (A : G.Cut X) (f : Mor X Y) (B : G.Cut Y) :
    G.cost A f B = gap (G.map f A) B :=
  G.cost_map ..

lemma cost_gap_comap (A : G.Cut X) (f : Mor X Y) (B : G.Cut Y) :
    G.cost A f B = gap A (G.comap f B) :=
  G.cost_comap ..

lemma gap_inf (A B A' B' : G.Cut X) :
    gap (A ⊓ B) (A' ⊓ B') ≤ gap A A' + gap B B' :=
  (le_add_of_nonneg_left (gap_nonneg ..)).trans (gap_sup_add_gap_inf ..)

lemma gap_sup (A B A' B' : G.Cut X) :
    gap (A ⊔ B) (A' ⊔ B') ≤ gap A A' + gap B B' :=
  (le_add_of_nonneg_right (gap_nonneg ..)).trans (gap_sup_add_gap_inf ..)

/-- A cost gain between outputs equals the piece of the image in the band. -/
lemma cost_difference {B B' : G.Cut Y}
    (A : G.Cut X) (f : Mor X Y) (hb : B ≤ B') :
    G.cost A f B - G.cost A f B' = gap (G.map f A ⊓ B') B := by
  rw [G.cost_map, G.cost_map, G.gap_def, inf_assoc, inf_eq_right.mpr hb]
  ring

lemma cost_difference_mono {A A' : G.Cut X} {B B' : G.Cut Y}
    (f : Mor X Y) (ha : A ≤ A') (hb : B ≤ B') :
    G.cost A f B - G.cost A f B' ≤ G.cost A' f B - G.cost A' f B' := by
  rw [G.cost_difference A f hb, G.cost_difference A' f hb]
  exact gap_mono_left (inf_le_inf (G.map_mono f ha) le_rfl) B

end OAI.NumberTheory.Langlands.LatticeModifications.Palet
