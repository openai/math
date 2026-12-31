module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.FunMain
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Isobar.ParamTools

/-! Functorial transfer by global coefficient. -/

public section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

namespace Fun

open Isobar Param

variable [HasCoeff K] [HasLoc K] [Corr K] [ParamCorr K] [LocSM1 K]

private theorem spec {J : Type} {n : J → ℕ} (r : FRep ℂ (PiGL n))
    (I : J → Isobar F) (hr : r.IsContinuous) (hd : ∀ j, (I j).rank = n j) :
    (∃ V, IsComposite r (fun j ↦ (I j).globalParam K ι) V ∧
      (transfer r I).HasCoefficient V) ∧
    ∀ T, IsTransfer r I T ↔ T = transfer r I := by
  have hu j := (I j).unitary K ι
  obtain ⟨V, hv, hc⟩ := exists_composite hr hu fun j ↦ ((I j).dim K ι).trans (hd j)
  suffices h : (transfer r I).HasCoefficient V ∧ ∀ T, IsTransfer r I T ↔ T = transfer r I from
    ⟨⟨V,hc,h.1⟩,h.2⟩
  apply recipe _ hv
  · intro A ha
    constructor <;> intro v <;> simp only [ha, ParamCorr.params K ι]
    · exact hc.comp hu hv (locFin K ι v)
    · exact hc.comp hu hv (locInf K ι v)
  · exact fun A B ha hb v ↦ (ha.finite v).unique (hb.finite v)

theorem mainCoeff : MainCoeff K := by
  intro F _ _ ι J n r I hr hd
  exact (spec K ι r I hr hd).1

include K in
theorem main : Main := by
  intro F _ _ J n r I hr hd
  let ι := ClosureHom.of (algebraMap ℚ F)
  obtain ⟨⟨V, hc, hV⟩, h⟩ := spec K ι r I hr hd
  exact ⟨hV.rank.trans hc.dim, h⟩

end Fun
end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
