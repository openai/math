module

public import OAI.NumberTheory.Langlands.TensorMeasured
public import OAI.NumberTheory.Langlands.AcBasic
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.AFExact

/-!
# Unit simplicity

Nonzero maps out of the unit are monic, and dually for maps into it.
Reason: tensoring reflects zero. But the composite through the unit
agrees with the tensor product up to unit isomorphisms.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands
open scoped Ac

variable {C : Ac} [Abel C] [Measured C] {X Y : C}

private theorem zero_criterion : IsZeroA X ↔ len C X = 0 := by
  refine ⟨fun h => ?_, len_faithful C X⟩
  have e : ShortExactA (aid X) (0 : Mor X X) :=
    ⟨(IsoA.refl _).hom_monic,
      fun y => ⟨fun _ => ⟨y, Mor.aid_apply y⟩, fun _ => Mor.zero_apply _ _⟩,
      fun y => ⟨0, by rw [h.all_eq_zero y, Mor.map_zero]⟩⟩
  simpa using ((len C).add e).symm

variable [Tensor C] [TensorMeasured C]

theorem isZeroA_tObj :
    IsZeroA (X ⊗ₒ Y) ↔ IsZeroA X ∨ IsZeroA Y := by
  simp [zero_criterion]

theorem faithful_tLeft (h : ¬ IsZeroA X) : (tLeft X).Faithful :=
  (tLeft_exact _).faithful_iff.mpr fun _ hy => (isZeroA_tObj.mp hy).resolve_left h

theorem faithful_tRight (h : ¬ IsZeroA X) : (tRight X).Faithful :=
  (tRight_exact _).faithful_iff.mpr fun _ hy => (isZeroA_tObj.mp hy).resolve_right h

theorem not_isZeroA_tUnit : ¬ IsZeroA (tUnit C) := by simp [zero_criterion]

omit [Abel C] [Measured C] [TensorMeasured C] in
theorem tMap_via_tUnit (f : Mor X (tUnit C)) (g : Mor (tUnit C) Y) :
    f ⊗ₐ g ≫ₐ (tLUnit Y).hom = (tRUnit X).hom ≫ₐ f ≫ₐ g := by
  rw [← wr_seq_wl, Mor.seq_assoc, tLUnit_nat, tLUnit_tUnit,
    ← Mor.seq_assoc, tRUnit_nat, Mor.seq_assoc]

omit [Abel C] [Measured C] [TensorMeasured C] in
private theorem via_zero {f : Mor X (tUnit C)} {g : Mor (tUnit C) Y}
    (h : f ≫ₐ g = 0) :
    X ◁ₐ g ≫ₐ f ▷ₐ Y = 0 := by
  apply (tLUnit Y).hom_isIso.cancel_right.mp
  rw [wl_seq_wr, tMap_via_tUnit, h, Mor.seq_zero, Mor.zero_seq]

theorem Mor.monic_of_tUnit {g : Mor (tUnit C) Y} (h : g ≠ 0) : g.Monic := by
  apply g.exact_ker.monic_iff.mpr
  by_contra hk
  apply h
  apply faithful_tLeft (X := g.ker.obj) (fun h₀ => hk (h₀.eq_from _))
  apply ((tRight_exact Y).map_monic g.ker.incl_monic).cancel.mp
  rw [AF.map_zero, Mor.zero_seq]
  exact via_zero g.ker_incl_seq

theorem Mor.epic_to_tUnit {f : Mor X (tUnit C)} (h : f ≠ 0) : f.Epic := by
  apply f.exact_range.epic_iff.mpr
  by_contra hk
  apply h
  apply faithful_tRight (X := f.range.quot) (fun h₀ => hk (h₀.eq_to _))
  apply ((tLeft_exact X).map_epic f.range.proj_epic).cancel.mp
  rw [AF.map_zero, Mor.seq_zero]
  exact via_zero f.seq_range_proj

end OAI.NumberTheory.Langlands
