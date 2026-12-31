module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Perch.Listed
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Cart
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Journey

/-!
# Activation for journeys

A single station is ready for crossings (`Funded`) at every
eligible moon. In particular no switching is needed until an
actual crossing is invoked.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache
open DG Supply PIT Emission Cuisine Stereo

class StationLaw : Prop where
  funded [RoofLaw]
    {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
    {t : Twin} {m : S.Records} {h : Perch x U t.fx t.fy m}
    {M : Type} [GeneralizedBooleanAlgebra M]
    {p : x.Buttons} {s : ℕ → ℕ}
    {σ : Tide.Strait t} {r : Recipe U (x.lamp m) M} {l : Aglet I}
    (k : h.Listed p s σ r) (moon : h.Moon l) (Ω : M) :
    (h.cart σ r Ω l).Funded

end OAI.NumberTheory.Langlands.LatticeModifications.Cache
