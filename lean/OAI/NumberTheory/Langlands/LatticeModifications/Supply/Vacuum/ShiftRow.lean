module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.ShiftSingle

/-!
# Shifting a row
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum

open Finset Filter Dust
open scoped Topology


open scoped Ac
open _root_.OAI.NumberTheory.Langlands.LatticeModifications.Supply.Insert

variable {ι : Type} [Fintype ι] {N : Ac.{0}} [Tensor N] {X X' Y Y' : ι → N}
  {Z Z' D E A B : N}
  {c : Cost N} {t : Option ℝ} {e e' : ℝ} {f : ∀ i, Mor (X i ⊗ₒ Y i) Z}
  {z : Mor (Z ⊗ₒ D) (Z' ⊗ₒ D)} {n : ι → ℕ}

abbrev Copies (n : ι → ℕ) := (i : ι) × Fin (n i)

lemma rank_sources (m : c.Meter) (X : ι → N) (rA : c.rank A = 1) :
    c.rank (bipro fun i => X i ⊗ₒ A) = ∑ i, c.rank (X i) := by
  simp only [m.rank_bipro,m.rank_tensor,rA,mul_one]

lemma left_cost_row (m : c.Meter)
    {g : ∀ i, Mor (X' i ⊗ₒ Y i) Z'} (k : ∀ i, Left (f i) (g i) z)
    (p : ∀ i, Mor A (Y i ⊗ₒ E)) (rE : c.rank E = 1) (rD : c.rank D = 1) :
    c.cost (row f p) - c.loss z ≤ c.cost (row g p) := by
  obtain ⟨a,h⟩ := Classical.axiomOfChoice (fun i => (k i).lift (p i))
  have l := cost_between m (row f p ▷ₐ D) (flip ..) (z ▷ₐ E) (flip ..).symm
  rw [m.loss_wr,m.cost_wr,rE,rD,mul_one,mul_one] at l

  have d : row f p ▷ₐ D ≫ₐ (flip ..).hom ≫ₐ z ▷ₐ E ≫ₐ (flip ..).symm.hom =
      bipro.mapWr a ≫ₐ row g p ▷ₐ D := by
    apply bipro.ext_out_wr
    intro i
    rw [←Mor.seq_assoc,←wr_seq,row,bipro.incl_desc,
        ←Mor.seq_assoc _ (bipro.mapWr _),bipro.incl_mapWr,Mor.seq_assoc,
        ←wr_seq,row,bipro.incl_desc]
    exact h i
  rw [d] at l
  exact l.trans ((m.cost_seq_r ..).trans (by rw [m.cost_wr,rD,mul_one]))

lemma left_row (m : c.Meter) {g : ∀ i, Mor (X' i ⊗ₒ Y i) Z'}
    (k : ∀ i, Left (f i) (g i) z) (rD : c.rank D = 1)
    (h : Row c f n t e)
    (l : e + c.loss z + ∑ j : Copies n, (c.rank (X' j.1) - c.rank (X j.1)) ≤ e') :
    Row c g n t e' := by
  intro E P p rE kp v hv
  have a := h p rE kp v hv
  have d := left_cost_row m (fun j : Copies n => k j.1)
    (fun j => through (p j.1) (leg v j)) (by rw [m.rank_tensor,rE,hv.rank,mul_one]) rD
  rw [Cost.loss,rank_sources m _ hv.rank] at a ⊢
  rw [sum_sub_distrib] at l
  linarith

lemma right_cost_row (m : c.Meter) {g : ∀ i, Mor (X i ⊗ₒ Y' i) Z'}
    (k : ∀ i, Right (f i) (g i) z)

    (p : ∀ i, Mor A (Y i ⊗ₒ D ⊗ₒ E)) (rE : c.rank E = 1) :
    ∃ p' : ∀ i, Mor A (Y' i ⊗ₒ D ⊗ₒ E),
      c.cost (row f p) - c.loss z ≤ c.cost (row g p') := by
  obtain ⟨y,k⟩ := Classical.axiomOfChoice k
  refine ⟨fun i => feed (y i) (p i ≫ₐ (tAssoc ..).inv), ?_⟩
  have l := cost_between m (row f p) (tAssoc ..).symm (z ▷ₐ E) (tAssoc ..)
  rw [m.loss_wr, rE, mul_one] at l
  convert l using 2
  apply bipro.ext_out
  intro i
  rw [row,bipro.incl_desc, ← Mor.seq_assoc,row,bipro.incl_desc]
  exact (right_one (k i) (p i)).symm

lemma turn_row (m : c.Meter) (f : ∀ i, Mor (X i ⊗ₒ Y i) Z)
    (p : ∀ i, Mor A (Y i ⊗ₒ E)) (j : IsoA E B) :
    c.cost (row f (fun i => turn (p i) j)) = c.cost (row f p) := by
  have d : row f (fun i => turn (p i) j) = row f p ≫ₐ Z ◁ₐ j.hom := by
    apply bipro.ext_out
    intro i
    rw [row,bipro.incl_desc, ← Mor.seq_assoc,row,bipro.incl_desc,turn_one]
  rw [d]; exact m.cost_post _ ((tLeft Z).map_isIso j.hom_isIso)

lemma right_row [RotorKit.{0,0}] (hw : c.Workshop) {g : ∀ i, Mor (X i ⊗ₒ Y' i) Z'}
    (k : ∀ i, Right (f i) (g i) z) (rD : c.rank D = 1)

    (h : Row c f n none e) (l : e + c.loss z ≤ e') :
    Row c g n none e' := by
  intro E P p rE kp v hv
  have m := hw.toMeter
  let Q (i) := Y i ⊗ₒ D ⊗ₒ E
  obtain ⟨u,hu⟩ := hw.supply (bipro fun j : Copies n => Q j.1)
  let a (j : Copies n) := through (aid (Y j.1 ⊗ₒ D ⊗ₒ E)) (leg u j)
  have s : c.loss (row (fun j : Copies n => f j.1) a) ≤ e :=
    h (fun _ => aid _) (by rw [m.rank_tensor,rE,rD,mul_one])
      (fun _ => Or.inl ⟨aid _,Mor.aid_seq _⟩) u hu
  obtain ⟨a',d⟩ := right_cost_row m (fun j : Copies n => k j.1)
    (fun j => turn (a j) (tAssoc ..)) (by rw [m.rank_tensor,rE,hu.rank,mul_one])
  rw [turn_row m] at d
  have b := m.dominates_row hv (fun j => g j.1) (fun j => p j.1)
    (fun j => turn (a' j) (slideIso ..)) hu.rank (by rw [m.rank_tensor,rD,hu.rank,mul_one])
    (fun j => epi_through m (kp _) _)
  rw [turn_row m] at b
  rw [Cost.loss,rank_sources m _ hu.rank] at s
  rw [Cost.loss,rank_sources m _ hv.rank]
  linarith


end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum
