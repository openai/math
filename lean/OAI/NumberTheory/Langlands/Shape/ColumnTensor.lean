module

public import OAI.NumberTheory.Langlands.TensorSbBasic
public import OAI.NumberTheory.Langlands.ColumnKernel
import OAI.NumberTheory.Langlands.AFExact

/-!
# Presenting lifted columns
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Shape

open CategoryTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] [Tensor C]

variable [TensorExact C] {J : Type*} [Finite J] {A B D E : C}

theorem tRight_columns_ker_desc (f : J → Mor A B) {g : Mor D E} (hg : g.Monic) :
    (tRight D).columns (bipro.desc f).ker =
      (bipro.desc (fun j => f j ⊗ₐ g)).ker := by
  rw [(tRight D).columns_ker_desc (tRight_exact _)]
  have h := Sb.ker_desc_post (fun j => f j ⊗ₐ aid D) ((tLeft_exact B).map_monic hg)
  change _ = (bipro.desc (fun j => (tRight D).map (f j))).ker at h
  rw [← h]
  change (bipro.desc (fun j => (f j ⊗ₐ aid D) ≫ₐ (aid B ⊗ₐ g))).ker = _
  simp [← tMap_seq]

theorem tLeft_columns_ker_desc {f : Mor A B} (hf : f.Monic) (g : J → Mor D E) :
    (tLeft A).columns (bipro.desc g).ker =
      (bipro.desc (fun j => f ⊗ₐ g j)).ker := by
  rw [(tLeft A).columns_ker_desc (tLeft_exact _)]
  have h := Sb.ker_desc_post (fun j => aid A ⊗ₐ g j) ((tRight_exact E).map_monic hf)
  change _ = (bipro.desc (fun j => (tLeft A).map (g j))).ker at h
  rw [← h]
  change (bipro.desc (fun j => (aid A ⊗ₐ g j) ≫ₐ (f ⊗ₐ aid E))).ker = _
  simp [← tMap_seq]

end OAI.NumberTheory.Langlands.Shape
