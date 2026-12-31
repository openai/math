module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Apart
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Perch
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Kiosk

/-!
# Kiosk at a cache pair
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache
namespace Perch

open Supply PIT Emission Rees
variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} {x : Years K S}
    {U : UFrame I} {F G : Face} {m : S.Records}
    [Serre.Available.{0}] (h : Perch x U F G m)

/-- Full admissible X yard. The Y satellite is fixed. -/
abbrev kiosk (l : Aglet I) : Kiosk (x.machine m) where
  left := h.billX.stamp
  right := h.billY.stamp
  hedge := h.hedgeX
  viewer := x.viewer m
  pred := h.hedgeX.Grown
  satellite := l.root _
  mask := (x.viewer m).mask

end Perch
end OAI.NumberTheory.Langlands.LatticeModifications.Cache
