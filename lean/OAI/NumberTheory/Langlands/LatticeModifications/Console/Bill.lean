module

public import OAI.NumberTheory.Langlands.AbelLength
public import OAI.NumberTheory.Langlands.AF.Scales
public import OAI.NumberTheory.Langlands.AbelBipro
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.Length.LengthBipro
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.AI.AIRank

/-!
# Charging the kernel and cokernel
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Console
open scoped Ac

variable {C : Ac} [Abel C] [Measured C] {X Y X' Y' : C}

def shortfall (f : Mor X Y) : ℝ := len C Y - (len C).rk f

def bill (f : Mor X Y) : ℝ :=
  len C X - (len C).rk f + shortfall f

theorem rk_bridge (f : Mor X Y) (g : Mor X' Y') (i : IsoA X X') (j : IsoA Y Y')
    (h : f ≫ₐ j.hom = i.hom ≫ₐ g) :
    (len C).rk f = (len C).rk g := by
  rw [← (len C).rk_seq_monic _ j.hom_monic, h, (len C).rk_epic_seq i.hom_epic]

theorem bill_bridge (f : Mor X Y) (g : Mor X' Y') (i : IsoA X X') (j : IsoA Y Y')
    (h : f ≫ₐ j.hom = i.hom ≫ₐ g) :
    bill f = bill g := by
  rw [bill, bill, shortfall, shortfall, (len C).iso i, (len C).iso j, rk_bridge _ _ _ _ h]

theorem shortfall_scale {F : AF C C} {r : ℝ} (h : F.Scales r) (f : Mor X Y) :
    shortfall (F.map f) = r * shortfall f := by
  rw [shortfall, h.len_mul, h.rk_mul, ← mul_sub, shortfall]

theorem bill_scale {F : AF C C} {r : ℝ} (h : F.Scales r) (f : Mor X Y) :
    bill (F.map f) = r * bill f := by
  rw [bill, bill, h.len_mul, h.rk_mul, ← mul_sub, shortfall_scale h, ← mul_add]

variable {J : Ac} {F G : AF J C} {ι : Type}

theorem bill_sum [Fintype ι] (t : AT F G) {x : ι → J} (p : BiproData x) :
    bill (t.app p.obj) = ∑ i, bill (t.app (x i)) := by
  have aux (x) :
      bill (t.app (bipro x)) = bill (bipro.map fun i : ι => t.app (x i)) := by
    refine bill_bridge _ _ (F.biproIso x) (G.biproIso x) (bipro.ext_in fun i => ?_)
    rw [Mor.seq_assoc, AF.biproIso_hom_proj, Mor.seq_assoc, bipro.map_proj,
      AF.biproIso_hom_proj_seq, t.natural]
  rw [bill_bridge _ _ (F.iso p.iso) (G.iso p.iso) (t.natural p.iso.hom).symm, aux]
  simp only [bill, shortfall, (len C).apply_bipro, (len C).rk_bipro_map,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem shortfall_iso (u : AI F G) {x y} (f : Mor x y) :
    shortfall (F.map f) = shortfall (G.map f) := by
  rw [shortfall, shortfall, u.len_eq, u.rk_eq]

/-- Comparing rows across a functor by legwise iso. -/
theorem row_bridge [Finite ι] {x : ι → C} {y : ι → J} {z : J}
    (F : AF J C) (f : ∀ i, Mor (x i) X) (g : ∀ i, Mor (y i) z)
    (e : IsoA X (F z)) (u : ∀ i, IsoA (x i) (F (y i)))
    (h : ∀ i, f i ≫ₐ e.hom = (u i).hom ≫ₐ F.map (g i)) :
    bill (bipro.desc f) = bill (F.map (bipro.desc g)) := by
  refine bill_bridge _ _ ((bipro.iso u).trans (F.biproIso y).symm) e
    (bipro.ext_out fun i => ?_)
  simp only [IsoA.trans_hom, IsoA.symm_hom, bipro.iso_hom, Mor.seq_assoc,
    bipro.incl_desc_seq, bipro.incl_map_seq, F.incl_biproIso_inv_seq]
  rw [← F.map_seq, bipro.incl_desc, h]

theorem rk_row_bridge [Finite ι] {x : ι → C} {y : ι → J} {z : J}
    (F : AF J C) (f : ∀ i, Mor (x i) (F z)) (g : ∀ i, Mor (y i) z)
    (u : ∀ i, IsoA (x i) (F (y i))) (h : ∀ i, f i = (u i).hom ≫ₐ F.map (g i)) :
    (len C).rk (bipro.desc f) = (len C).rk (F.map (bipro.desc g)) := by
  refine rk_bridge _ _ ((bipro.iso u).trans (F.biproIso y).symm) (IsoA.refl _)
    (bipro.ext_out fun i => ?_)
  simp only [IsoA.trans_hom, IsoA.symm_hom, bipro.iso_hom, IsoA.refl_hom, Mor.seq_assoc,
    bipro.incl_desc_seq, bipro.incl_map_seq, F.incl_biproIso_inv_seq]
  rw [Mor.seq_aid, ← F.map_seq, bipro.incl_desc, h]

end OAI.NumberTheory.Langlands.LatticeModifications.Console
