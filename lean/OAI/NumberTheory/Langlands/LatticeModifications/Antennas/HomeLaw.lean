module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Home
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.DepotKeys

/-! # Home transfer -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open DG _root_.CategoryTheory

open Emission PIT Supply

/-- Air or Incl step at arbitrary rate preserves fixed-width generator
families. Reverse Incl needs matching age roofs and retraction. -/
class HomeLaw : Prop where
  air {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I J : Type} {S : Theme I} {T : Theme J} {x : Years K S} {y : Years K T}
    {U : UFrame I} {V : UFrame J} {π : U.Branch V}
    {k : Shift x π y} {p q t F m n r} :
    k.Air p q t F m n r → Home ((bareDepot K .direct).emit k F m n)
  incl {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {S : Theme I} {x : Years K S}
    {U : UFrame I} {p t F m n r} :
    x.Incl U p t F m n r → Home (x.next U .direct F m F n)
  back {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {S : Theme I} {x : Years K S}
    {U : UFrame I} {p t d e F m n r}
    {β : house x U F n ⟶ house x U F m} :
    x.Incl U p t F m n r →
    x.Age U p t d F m → x.Age U p t e F n → d ⊆ e →
    (∃ u ∈ d, ∀ v ∈ e, v.tempo ≤ u.tempo) →
    Nonempty ((x.next U .direct F m F n).h ⋙ β.h ≅ 𝟭 _) → Home β

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
