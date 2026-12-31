module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Dock
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Wharf.Tower

/-! Tower docks. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open Cuisine Emission Tube Antennas Gear Stereo
open _root_.CategoryTheory
namespace Dock

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {M : Type} [GeneralizedBooleanAlgebra M]
  {t : Twin} {σ : Tide.Strait t} {s : ℕ → ℕ}
  {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
  {m : S.Records} {h : Perch x U t.fx t.fy m}
  {p : x.Buttons} {r : Recipe U (x.lamp m) M}
  (H : h.Listed p s σ r)

abbrev towerL : (L H).Tower false where
  toRig := rigL H
  rises := .of_forall fun _ => le_rfl
  airspace := rfl

abbrev towerR : (R H).Tower true where
  toRig := rigR H
  rises := (rigR H).via_le
  airspace := rfl
