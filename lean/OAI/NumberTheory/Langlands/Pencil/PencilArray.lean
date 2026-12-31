module

public import OAI.NumberTheory.Langlands.DiffusePencil
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import Mathlib.Algebra.Group.Commute.Hom

/-! # Finite independent diffuse parameters -/

public section

namespace OAI.NumberTheory.Langlands.Pencil

open CategoryTheory.Langlands

open scoped Ac

variable {C : Ac} [SemTensor C]
variable {L X Y : C} {t : Mor L L} {x : Mor X X}

/-- Adding a spectator preserves the pairwise invertible difference criterion. -/
theorem cross (ht : t.Diffuse) {e : IsoA X (L ⊗ₒ Y)}
    (he : x ≫ₐ e.hom = e.hom ≫ₐ t ▷ₐ Y) :
    (t ▷ₐ X - L ◁ₐ x).IsIso := by
  have i := (tRight Y).map_isIso ht
  change (_ ▷ₐ Y).IsIso at i
  have a := (tAssoc L L Y).hom_isIso
  have j : (t ▷ₐ (L ⊗ₒ Y) - L ◁ₐ (t ▷ₐ Y)).IsIso := by
    refine Mor.IsIso.of_seq_right ?_ a
    have h := i.seq a
    rw [sub_tMap, Mor.sub_seq, tAssoc_nat, tAssoc_nat, tMap_aid, ← Mor.seq_sub] at h
    exact h
  have b : (L ◁ₐ e.hom).IsIso := (tLeft L).map_isIso e.hom_isIso
  refine Mor.IsIso.of_seq_left ?_ b
  rw [Mor.sub_seq, wr_seq_wl, ← wl_seq_wr, ← wl_seq, he, wl_seq, ← Mor.seq_sub]
  exact b.seq j

private theorem move {e : IsoA X (L ⊗ₒ Y)}
    (he : x ≫ₐ e.hom = e.hom ≫ₐ t ▷ₐ Y) :
    ∃ e' : IsoA (L ⊗ₒ X) (L ⊗ₒ (Y ⊗ₒ L)), L ◁ₐ x ≫ₐ e'.hom = e'.hom ≫ₐ t ▷ₐ (Y ⊗ₒ L) := by
  refine ⟨(tBraid ..).trans ((e.tensor (.refl _)).trans (tAssoc ..)), ?_⟩
  change L ◁ₐ x ≫ₐ (tBraid ..).hom ≫ₐ e.hom ▷ₐ L ≫ₐ (tAssoc ..).hom =
    (_ ≫ₐ _ ≫ₐ _) ≫ₐ t ▷ₐ (Y ⊗ₒ L)
  rw [← Mor.seq_assoc, tBraid_nat]
  simp only [Mor.seq_assoc]
  rw [← Mor.seq_assoc _ (e.hom ▷ₐ L), ← wr_seq, he, wr_seq, Mor.seq_assoc, tAssoc_nat, tMap_aid]
  rfl

/-- n-fold tensor power when n ≥ 1, allowing either bracketing recursion. -/
inductive Power (L : C) : ℕ → C → Prop
  | one : Power L 1 L
  | left {n X} : Power L n X → Power L (n+1) (L ⊗ₒ X)
  | right {n X} : Power L n X → Power L (n+1) (X ⊗ₒ L)

/-- Take n independent copies, plus one trailing L for convenience. -/
theorem replicas (ht : t.Diffuse) (n : ℕ) :
    ∃ (X : C) (r : Fin n → Mor X X),
      Power L (n+1) X ∧ (∀ i j, Commute (r i) (r j)) ∧
      (∀ i j, i ≠ j → (r i - r j).IsIso) ∧
      ∀ i, ∃ (Y : C) (e : IsoA X (L ⊗ₒ Y)), Power L n Y ∧
        r i ≫ₐ e.hom = e.hom ≫ₐ t ▷ₐ Y := by
  induction n with
  | zero =>
    exact ⟨L, Fin.elim0, .one, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨X,r,hx,comm,diff,h⟩ := ih
    have c i : Commute (t ▷ₐ X) (L ◁ₐ r i) :=
      (wl_seq_wr ..).trans (wr_seq_wl ..).symm
    have d i : (t ▷ₐ X - L ◁ₐ r i).IsIso := by
      obtain ⟨_,_,_,he⟩ := h i
      exact cross ht he
    refine ⟨L ⊗ₒ X, Fin.cons (t ▷ₐ X) (fun i => L ◁ₐ r i), .left hx, ?_, ?_, ?_⟩
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [Fin.cons_zero,Fin.cons_succ]
      · exact .refl _
      · exact c _
      · exact (c _).symm
      · exact (comm _ _).map ((tLeft L).endHom X)
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp only [Fin.cons_zero, Fin.cons_succ] <;> intro e
      · exact False.elim (e rfl)
      · exact d _
      · rw [← Mor.isUnit_iff, ← neg_sub]
        exact ((Mor.isUnit_iff _).mpr (d _)).neg
      · rw [← tMap_sub]
        exact (tLeft L).map_isIso (diff _ _ (fun u => e (congrArg _ u)))
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨X,.refl _,hx,by simp⟩
      | succ j =>
        rw [Fin.cons_succ]
        obtain ⟨_,_,hy,he⟩ := h j
        obtain ⟨_,e⟩ := move he
        exact ⟨_,_,.right hy,e⟩
