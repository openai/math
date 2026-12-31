module

public import OAI.NumberTheory.Langlands.PP.CutsBasic

/-! Changing coordinates by isomorphisms. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.PP

open scoped Ac

variable {C : Ac} (S : PP C) {X X' Y Y' : C} (e : IsoA X X') (e' : IsoA Y Y')

theorem map_hom_inf (p q) : S.map e.hom (p ⊓ q) = S.map e.hom p ⊓ S.map e.hom q := by
  simp only [map_hom, pre_inf]

theorem map_inv_inf (p q) : S.map e.inv (p ⊓ q) = S.map e.inv p ⊓ S.map e.inv q :=
  S.map_hom_inf e.symm p q

theorem pre_hom_sup (p q) : S.pre e.hom (p ⊔ q) = S.pre e.hom p ⊔ S.pre e.hom q := by
  simp only [← map_inv, map_sup]

theorem pre_inv_sup (p q) : S.pre e.inv (p ⊔ q) = S.pre e.inv p ⊔ S.pre e.inv q :=
  S.pre_hom_sup e.symm p q

theorem map_hom_injective : Function.Injective (S.map e.hom) := (S.iso e).injective

theorem map_inv_injective : Function.Injective (S.map e.inv) := S.map_hom_injective e.symm

theorem map_hom_eq_iff {p q} : S.map e.hom p = q ↔ p = S.map e.inv q := by
  constructor
  · rintro rfl; exact (S.map_inv_hom _ _).symm
  · rintro rfl; exact S.map_hom_inv _ _

theorem map_inv_eq_iff {p q} : S.map e.inv q = p ↔ q = S.map e.hom p :=
  S.map_hom_eq_iff e.symm

variable {f : Mor X Y} {g : Mor X' Y'}

theorem map_hom_map (h : f ≫ₐ e'.hom = e.hom ≫ₐ g) (p) :
    S.map e'.hom (S.map f p) = S.map g (S.map e.hom p) := by
  rw [← map_seq, h, map_seq]

theorem map_hom_pre (h : f ≫ₐ e'.hom = e.hom ≫ₐ g) (q) :
    S.map e.hom (S.pre f q) = S.pre g (S.map e'.hom q) := by
  rw [map_hom_eq_iff, map_inv, ← pre_seq, ← h, pre_seq, map_hom, pre_hom_inv]

theorem map_inv_map (h : f ≫ₐ e'.hom = e.hom ≫ₐ g) (p) :
    S.map e'.inv (S.map g p) = S.map f (S.map e.inv p) := by
  rw [map_inv_eq_iff, S.map_hom_map e e' h, map_hom_inv]

theorem map_inv_pre (h : f ≫ₐ e'.hom = e.hom ≫ₐ g) (q) :
    S.map e.inv (S.pre g q) = S.pre f (S.map e'.inv q) := by
  rw [map_inv_eq_iff, S.map_hom_pre e e' h, map_hom_inv]

end OAI.NumberTheory.Langlands.PP
