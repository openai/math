module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Grid

/-! # Isomorphisms of grids -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Grid

open Space
open scoped Ac

variable {C D : Ac} [Space C] [Space D] {G : Type} [AddCommGroup G]
variable {X Y Z : C}

/-- Isomorphism intertwining two grids. -/
def Related (a : Grid G X) (b : Grid G Y) (i : IsoA X Y) : Prop :=
  ∀ u f, a.move u f ≫ₐ i.hom = i.hom ≫ₐ b.move u f

namespace Related

variable {a : Grid G X} {b : Grid G Y} {c : Grid G Z} {i : IsoA X Y} {j : IsoA Y Z}

theorem refl (a : Grid G X) : a.Related a (.refl X) := by
  intro u f; simp

theorem trans (h : a.Related b i) (h' : b.Related c j) : a.Related c (i.trans j) := by
  intro u f
  rw [IsoA.trans_hom, ← Mor.seq_assoc, h, Mor.seq_assoc, h', Mor.seq_assoc]

theorem map (h : a.Related b i) (F : AF C D) (hf : Linear F) :
    (a.map F hf).Related (b.map F hf) (F.iso i) := by
  intro u f
  rw [map_move, map_move, show (F.iso i).hom = F.map i.hom from rfl, ← F.map_seq, ← F.map_seq, h]

end Related

theorem exists_related (a : Grid G X) (i : IsoA X Y) : ∃ b : Grid G Y, a.Related b i := by
  let e : Mor X X →ₐ[ED.K0] Mor Y Y :=
    { toFun := fun f => i.inv ≫ₐ f ≫ₐ i.hom
      map_one' := by change _ ≫ₐ aid _ ≫ₐ _ = aid _; simp
      map_zero' := by simp
      map_add' := by simp [Mor.seq_add, Mor.add_seq]
      map_mul' := by simp [Mor.mul_def]
      commutes' := by
        intro c
        rw [algebraMap_apply, algebraMap_apply, nat, IsoA.inv_hom_seq] }
  refine ⟨a.post e, fun u f => ?_⟩
  rw [post_move]
  exact (i.hom_inv_seq _).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Grid
