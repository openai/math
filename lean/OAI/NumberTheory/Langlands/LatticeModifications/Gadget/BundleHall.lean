module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Insert.Bundle
public import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Pile
public import OAI.NumberTheory.Langlands.LatticeModifications.Gadget.SlabHall
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Weighted rows give Hall on bundles
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gadget

open CategoryTheory.Langlands
open scoped Ac

variable {N : Ac.{0}} [Tensor N] {X Y Z : N}
variable {C : Ac.{0}} [Abel C] [Measured C] [TauDepth C] [SemTensor C] [ProfileTensor C]
variable (G : Gadget N C)

open Palet Supply.Insert

variable {G}
variable {D E X' Y' : N}
variable {U : G.c.Cut (X ⊗ₒ D)} {S : G.c.Cut (Y ⊗ₒ E)}
  {f : Mor (X ⊗ₒ Y) Z} {V : G.c.Cut (Z ⊗ₒ (D ⊗ₒ E))}

lemma Block.map_left {f' : Mor (X' ⊗ₒ Y') Z} {S' : G.c.Cut (Y' ⊗ₒ E)}
    (h : G.Block U S f V)
    (a : Mor X X') (b : Mor Y' Y)
    (sq : X ◁ₐ b ≫ₐ f = a ▷ₐ Y' ≫ₐ f')
    (hs : G.c.Leads S' (b ▷ₐ E) S) :
    G.Block (G.c.map (a ▷ₐ D) U) S' f' V := by
  have nat : (a ▷ₐ D) ▷ₐ (Y' ⊗ₒ E) ≫ₐ swim f' D E =
      (X ⊗ₒ D) ◁ₐ (b ▷ₐ E) ≫ₐ swim f D E := by
    calc
      _ = swim (a ▷ₐ Y' ≫ₐ f') D E := by unfold swim plug; strings
      _ = _ := by rw [← sq]; unfold swim plug; strings
  rw [Block, ← G.c.map_aid S', ← G.map_rect, Leads,
    ← G.c.map_seq, nat]
  exact (G.leads_rect leads_aid hs).seq h

variable {ι : Type}

lemma Block.sup {M : ι → G.c.Cut (X ⊗ₒ D)}
    (h : ∀ i, G.Block (M i) S f V) (s : Finset ι) :
    G.Block (s.sup M) S f V := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Block, Leads, Finset.sup_empty, bot_rect, G.c.map_bot]; exact bot_le
  | @insert i s hi ih =>
    rw [Block, Leads, Finset.sup_insert, sup_rect, G.c.map_sup]
    exact sup_le (h i) ih

variable [Fintype ι] {A B : ι → N} {e : ℝ}

lemma PaysRow.bundle {f : ∀ i, Mor (A i ⊗ₒ B i) Z}
    {P : ∀ i, G.c.Cut (B i ⊗ₒ E)}
    (h : G.PaysRow f (fun _ => 1) P e) :
    G.Pays (bundle f) (G.c.stackCut P) e := by
  intro D hD U V hb
  apply (G.c.size_le_proj ((tRight D).mapBipro (biproData A)) U).trans
  let M i := G.c.map (bipro.proj A i ▷ₐ D) U
  have k (i : ι) : G.Block (M i) (P i) (f i) V :=
    hb.map_left _ _ (incl_bundle_right _ _) ((G.c.stackCut_piled P).incl i)
  have q := h D hD M V k
  simp only [one_mul] at q
  exact q

lemma PaysRow.repeat_fin {f : ∀ i, Mor (A i ⊗ₒ B i) Z}
    {P : ∀ i, G.c.Cut (B i ⊗ₒ E)} {w : ι → ℝ}
    (h : G.PaysRow f w P e) (k : ι → ℕ) (hw : ∀ i, k i ≤ w i) :
    G.PaysRow (fun p : (i : ι) × Fin (k i) => f p.1)
      (fun _ => 1) (fun p => P p.1) e := by
  intro D hD U V hb
  let M (i : ι) : G.c.Cut (A i ⊗ₒ D) := Finset.univ.sup fun j => U ⟨i,j⟩
  apply le_trans _ (h D hD M V (fun i => Block.sup (fun j => hb ⟨i,j⟩) _))
  rw [Fintype.sum_sigma]
  simp only [one_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  calc
    _ ≤ ∑ _ : Fin (k i), G.c.size (M i) :=
      Finset.sum_le_sum fun j hj => by
        let T : Fin (k i) → G.c.Cut (A i ⊗ₒ D) := fun z => U ⟨i,z⟩
        have l := Finset.le_sup (f := T) hj
        exact G.c.size_mono (X := A i ⊗ₒ D) l
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hw i) (G.c.size_nonneg _)

end OAI.NumberTheory.Langlands.LatticeModifications.Gadget
