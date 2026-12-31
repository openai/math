module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Gap
public import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Block

/-!
# More cost inequalities
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palet
open scoped Ac

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C]
  (G : Palet N C) {X Y Z : N}

lemma cost_triangle (A : G.Cut X) (f : Mor X Y) (B : G.Cut Y)
    (g : Mor Y Z) (D : G.Cut Z) :
    G.cost A (f ≫ₐ g) D ≤ G.cost A f B + G.cost B g D := by
  rw [G.cost_seq, G.cost_gap_comap, G.cost_gap A, G.cost_gap_comap]
  exact gap_triangle ..

lemma cost_zero (A : G.Cut X) (B : G.Cut Y) :
    G.cost A 0 B = 0 :=
  (G.cost_eq_zero ..).mpr leads_zero

lemma comap_leads (B : G.Cut Y) (f : Mor X Y) :
    G.Leads (G.comap f B) f B :=
  (G.map_le f).mpr le_rfl

lemma cost_neg (A : G.Cut X) (f : Mor X Y) (B : G.Cut Y) :
    G.cost A (-f) B = G.cost A f B := by
  have h : G.comap (-f) B = G.comap f B := by
    refine le_antisymm ((G.map_le _).mp ?_) ((G.map_le _).mp (G.comap_leads B f).neg)
    simpa [Leads] using (G.comap_leads B (-f)).neg
  rw [G.cost_gap_comap, G.cost_gap_comap, h]

lemma gap_right_inf (A B D : G.Cut X) :
    gap A (B ⊓ D) ≤ gap A B + gap A D := by
  simpa using G.gap_inf A A B D

lemma cost_add_le (A : G.Cut X) (f g : Mor X Y) (B : G.Cut Y) :
    G.cost A (f+g) B ≤ G.cost A f B + G.cost A g B := by
  rw [G.cost_gap_comap, G.cost_gap_comap, G.cost_gap_comap]
  apply le_trans _ (G.gap_right_inf ..)
  exact gap_anti_right ((G.map_le _).mp
    (((G.comap_leads B f).mono inf_le_left le_rfl).add
      ((G.comap_leads B g).mono inf_le_right le_rfl))) _

variable {ι : Type}

lemma cost_sum_le (A : G.Cut X) (f : ι → Mor X Y) (B : G.Cut Y) (s : Finset ι) :
    G.cost A (∑ i ∈ s, f i) B ≤ ∑ i ∈ s, G.cost A (f i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cost_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (G.cost_add_le ..).trans (add_le_add le_rfl ih)

variable [Fintype ι] {V : ι → N}
variable {G}

lemma Piled.gap_eq {P : BiproData V} {a b : ∀ i, G.Cut (V i)} {A B : G.Cut P.obj}
    (h : G.Piled P a A) (k : G.Piled P b B) :
    gap A B = ∑ i, gap (a i) (b i) := by
  simp only [G.gap_def, h.size, (h.inf k).size, Finset.sum_sub_distrib]

lemma Piled.cost_le {P : BiproData V} {a : ∀ i, G.Cut (V i)} {B : G.Cut P.obj}
    (h : G.Piled P a B) (A : G.Cut X) (f : Mor X P.obj) :
    G.cost A f B ≤ ∑ i, G.cost A (f ≫ₐ P.proj i) (a i) := by
  conv_lhs => rw [← Mor.seq_aid f, ← P.total, Mor.seq_sum]
  refine (G.cost_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← Mor.seq_assoc]
  apply (G.cost_triangle _ _ (a i) _ _).trans
  rw [(G.cost_eq_zero ..).mpr (h.incl i), add_zero]

lemma Piled.gap_le {P : BiproData V} {a : ∀ i, G.Cut (V i)} {B : G.Cut P.obj}
    (h : G.Piled P a B) (A : G.Cut P.obj) :
    gap A B ≤ ∑ i, G.cost A (P.proj i) (a i) := by
  simpa only [Mor.aid_seq, G.cost_gap, G.map_aid] using h.cost_le A (aid _)

end OAI.NumberTheory.Langlands.LatticeModifications.Palet
