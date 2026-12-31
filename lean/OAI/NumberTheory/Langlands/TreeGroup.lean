module

public import OAI.NumberTheory.Langlands.BlockMotion

/-!
# Grouping and entries
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands

open bipro
open scoped Ac

variable {A : Ac} {X Y : A}
  {K I J K' I' J' : Type*}
  [Finite K] [Finite I] [Finite J] [Finite K'] [Finite I'] [Finite J']

namespace copies

variable (e : K ≃ I × J) (d : K' ≃ I' × J')

theorem pack_join (X : A) (i : I) (j : J) :
    incl _ (e.symm (i,j)) ≫ₐ (packProd X e).inv =
      incl (fun _ => X) j ≫ₐ incl (fun _ => copies J X) i := by
  simp [packProd, reindex, ← Mor.seq_assoc]

theorem pack_project (X : A) (i : I) (j : J) :
    (packProd X e).hom ≫ₐ proj _ (e.symm (i,j)) =
      proj _ i ≫ₐ proj _ j := by
  simp [packProd, reindex]

theorem pack_square
    {f : Mor (copies K X) (copies K' Y)}
    {g : Mor (copies I (copies J X)) (copies I' (copies J' Y))}
    (h : ∀ i' j' i j, entry f (d.symm (i',j')) (e.symm (i,j)) =
      entry (entry g i' i) j' j) :
    f ≫ₐ (packProd Y d).inv = (packProd X e).inv ≫ₐ g := by
  suffices f = (packProd X e).inv ≫ₐ g ≫ₐ (packProd Y d).hom by
    rw [this]
    simp
  apply bipro.ext
  intro k' k
  obtain ⟨⟨i', j'⟩,rfl⟩ := d.symm.surjective k'
  obtain ⟨⟨i, j⟩,rfl⟩ := e.symm.surjective k
  rw [h]
  simp only [entry, Mor.seq_assoc, pack_project]
  rw [← Mor.seq_assoc _ (packProd ..).inv, pack_join, Mor.seq_assoc]

end copies

namespace NFlag

variable [Abel A] {n : ℕ}
  {F : NFlag n (Sb (copies K X))} {G : NFlag n (Sb (copies K' Y))}

theorem Loss.group
    {f : Mor (copies K X) (copies K' Y)}
    {t} (loss : Loss f F G t)
    (e : K ≃ I × J) (d : K' ≃ I' × J')
    {g : Mor (copies I (copies J X)) (copies I' (copies J' Y))}
    (h : ∀ i' j' i j, entry f (d.symm (i',j')) (e.symm (i,j)) =
      entry (entry g i' i) j' j) :
    Loss g (F.group e) (G.group d) t :=
  loss.along _ _ (copies.pack_square e d h)


variable [QLinear A]

theorem MatLoss.group_right
    (e : K ≃ I × J) {M : Matrix J J ℚ} {t}
    (loss : F.MatLoss (blockMat (e.trans (Equiv.prodComm ..)) (e.trans (Equiv.prodComm ..)) M) t) :
    Loss (bipro.map (fun _ : I => scalar X M)) (F.group e) (F.group e) t := by
  classical
  apply Loss.group loss
  intro a b i j
  simp only [entry_scalar, blockMat_apply, Equiv.trans_apply, Equiv.apply_symm_apply,
    Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  split
  · subst a; simp
  · rw [entry_map_ne _ (Ne.symm ‹_›)]
    simp

end NFlag

end OAI.NumberTheory.Langlands

