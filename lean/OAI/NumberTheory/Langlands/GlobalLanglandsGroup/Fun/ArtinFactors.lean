module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Analytic
import OAI.NumberTheory.Langlands.LocalChar.ArchClass
import OAI.NumberTheory.Langlands.HeckeCharacterProduct
import OAI.NumberTheory.Langlands.ParamRestriction
import OAI.NumberTheory.Langlands.ParamRoots
import OAI.NumberTheory.Langlands.SwanParam

/-! Classical formulas in the geometric Frobenius convention. -/

public section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun

variable {F : Type} [Field F] [NumberField F]
  (P : Param (AbsGal F))

private theorem local_eq (v : Place F) :
    artinLocal P.dual 1 v = (P.galoisLocal v).dual := by
  simp [artinLocal, Param.galoisLocal, Param.dual_comp]

private theorem inv_eq (v : FinPlace F) :
    artinInv P.dual 1 v = (inertiaInvariants P v).dual := by
  rw [artinInv, local_eq, Param.fixed_dual]
  rfl

private theorem exponent_eq (v : FinPlace F) :
    artinExponent P.dual 1 v = artinLocalConductor P v := by
  rw [artinExponent, inv_eq, local_eq, Param.swan_dual, Param.dim_dual, Param.dim_dual]
  rfl

theorem geometricArtin_eq :
    geometricArtin P = P.galoisFamily.euler := by
  have h : artinFamily P.dual 1 = P.galoisFamily := by
    apply ParamFamily.ext
    · exact P.dim_dual
    · funext v
      rw [artinFamily_finite, local_eq, Param.dual_dual]
      rfl
    · funext v
      rw [artinFamily_infinite, local_eq, Param.dual_dual]
      rfl
  rw [geometricArtin, artinEuler, h]

open WeilDegree

theorem artinFactors [ArtinTheory] : ArtinFactors P := by
  have L := artinLaws P.dual 1
  constructor
  · simpa only [geometricArtin, exponent_eq, Param.dim_dual] using L.conductor
  · simpa only [exponent_eq] using L.eventually_exponent
  · intro v φ hφ
    have h : deg φ⁻¹ = 1 := by simp [hφ]
    rw [geometricArtin, L.roots _ _ h, inv_eq, Param.roots_dual_eq, inv_inv]
  · intro v hv
    have hi : (artinConj v)⁻¹ = artinConj v := by
      rw [artinConj, ← map_inv, AbsGal.arch_inv]
    have hs : artinShift 1 v = fun z ↦ if z = 1 then 0 else 1 := by
      funext z; simp [artinShift]
    rw [geometricArtin, L.arch_real _ hv, Param.roots_dual_eq, hi, hs]
  · intro v hv
    rw [geometricArtin, L.arch_complex _ hv]
    simp [LocalChar.shifts, LocalChar.shift, hv]

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun
