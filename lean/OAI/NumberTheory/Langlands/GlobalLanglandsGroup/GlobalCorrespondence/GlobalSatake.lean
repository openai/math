module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.GlobalCorrespondence
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LLCAPI
public import OAI.NumberTheory.Langlands.Param.ParamGood
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Bridge
import OAI.NumberTheory.Langlands.LocOps
import OAI.NumberTheory.Langlands.URep.Class.UnitaryBridge
import OAI.NumberTheory.Langlands.Param.EulerRoots

/-! All spherical places in the correspondence, with arithmetic Frobenius. -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open _root_.NumberField

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [Stabilizers K] [FullLocal K] [FullLocalBasic K] [GenuineWeil K]
    [HasCoeff K]
    {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F} {n : ℕ}
    [LocalReciprocityGL]

open URep.Class

variable [Satake.Classify]
    (h : GlobalCorrespondence K ι n) (π : UCusp F n) (v : FinPlace F)

include h

/-- At every spherical finite place, `Xπ` reads the Satake class on
every arithmetic Frobenius. -/
theorem GlobalCorrespondence.satake (hs : (π.loc v).Spherical)
    {f} (hf : f ∈ frobs K ι v) :
    (xRep K ι π).roots f = π.satake v := by
  let X := (xRep K ι π).dual.toParam
  have e : localRec (π.loc v).toIrr = X.locFin v :=
    h.finite π v (Prolong.std K ι v)
  have hs' := (HilbDual.spherical_toIrr _).mpr hs
  have r := LocalReciprocityGL.isRec v.Comp
  have hu : (X.locFin v).Unramified := e ▸ (r.unramified _).mpr hs'
  have hg := (unramified_locFin ..).mp hu
  have := locPlaced K
  change _ = (π.loc v).satake
  rw [← hs.satake_toIrr, ← r.satake hs', e, hu.eulerRoots_frob, ← Param.gFrobRoots_eq,
    Param.gFrobRoots, gFrob, hg.roots_inv_eq (LocPlaced.aFrob_mem ..) hf]
  rw [show X = (xRep K ι π).toParam.dual from toParam_dual _, Param.roots_dual_eq,
    inv_inv, roots_toParam]

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
