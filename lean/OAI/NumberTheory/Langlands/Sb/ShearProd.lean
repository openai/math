module

public import OAI.NumberTheory.Langlands.AbelShear
public import OAI.NumberTheory.Langlands.Sb.Prod

/-! Intersecting a product of subobjects with its shear. -/

public section

namespace OAI.NumberTheory.Langlands.Sb
open scoped Ac
open bip

variable {C : Ac} [Abel C] {X Y : C}

theorem push_shear_prod_inf (S : Sb X) (T : Sb Y) (f : Mor X Y) :
    (shear f).hom.push (S.prod T) ⊓ S.prod T = (S ⊓ f.pull T).prod T := by
  apply le_antisymm
  · rintro _ ⟨⟨z, hz, rfl⟩, hx, hy⟩
    refine ⟨⟨hx, ?_⟩, hy⟩
    rw [Mor.mem_pull]
    simpa [shear, add_comm] using T.sub_mem hy hz.2
  · rintro z ⟨⟨hx, hx'⟩, hy⟩
    rw [Mor.mem_pull] at hx'
    refine ⟨⟨(shear f).inv z, ?_, by simp⟩, hx, hy⟩
    simpa [shear, ← sub_eq_add_neg] using And.intro hx (T.sub_mem hy hx')

theorem push_shear_aid_prod_inf (S T : Sb X) :
    (shear (aid X)).hom.push (S.prod T) ⊓ S.prod T = (S ⊓ T).prod T := by
  have : (aid X).pull T = T := ext fun _ => by simp
  rw [push_shear_prod_inf, this]

end OAI.NumberTheory.Langlands.Sb

