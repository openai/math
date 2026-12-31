module

public import OAI.RepresentationTheory.Langlands.SCusp.CuspExist
import OAI.RepresentationTheory.Langlands.SCusp.DetectorConstruction
import OAI.NumberTheory.Langlands.StdCharacterLocal
import OAI.NumberTheory.Langlands.BZ.BasicTheoryClosure
import OAI.NumberTheory.Langlands.BZCuspidality
import OAI.NumberTheory.Langlands.BZ.Central

/-!
# Closure: CuspExist
-/

namespace OAI.RepresentationTheory.Langlands.SCusp

open NumberTheory.Langlands

open BZ

public theorem cuspExist : CuspExist := by
  refine { test := ?_, cusp := ?_ }
  · intro K _ _ _ n
    obtain ⟨H, χ, d⟩ := exists_detector _ (stdCharacter_ne_one K) n
    exact ⟨⟨H,d.isOpen⟩, ⟨χ,d.continuous⟩, d.compact, d.scalar, d.detect⟩
  · intro K _ _ _ n hn
    have : BasicTheory K := basicTheory K
    obtain ⟨H, χ, d⟩ := exists_detector _ (stdCharacter_ne_one K) n
    obtain ⟨π, hi, hc, hz⟩ := d.exists_cuspidal
    let x := Irr.ofRep π
    have hc : Cuspidal x.rep := (Irr.isIso_ofRep hi).bz_cuspidal_iff.mpr hc
    have hz : x.central = 1 := x.central_eq (hz.of_iso (Irr.isIso_ofRep hi).symm)
    have hu : x.rep.Unitarizable := by
      apply BasicTheory.cuspidal_unitary x.irred hc
      change x.central.IsUnitary
      rw [hz]
      intro z
      simp
    exact ⟨⟨x, hn, hc, hu⟩, rfl, hz⟩

end OAI.RepresentationTheory.Langlands.SCusp
