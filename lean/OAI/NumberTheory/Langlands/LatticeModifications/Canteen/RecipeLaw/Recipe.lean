module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Harbor
public import OAI.NumberTheory.Langlands.LatticeModifications.Canteen.Test
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BrookeCurrent

/-!
# Vertical comparison via dual harvest
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Canteen
open _root_.CategoryTheory AG Space Wall

attribute [local instance_reducible] Roster.duo
variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [ChartChow R.k] [Good (pt R.k)]

/--
The orchard trace comparison passes through to vertical charges.
This uses the `Survey` tests to identify the localized charges.
-/
class RecipeLaw (S : Shape R) : Prop where
  cash
    {I : Type} [Fintype I] {O : Layer S} {P : Layer S.duo} [NeZero O.level] [NeZero P.level]
    {f : Fan S} {j : f.Jib} (hj : j.Running f.yachtOp)
    {T} {X : Model O T} {W : X.farm.Skiff f.yachtLoad} (hw : W.Valid)
    {X' : Farm P} {W' : X'.Skiff (Payload.bare _)} (hw' : W'.Valid)
    {D D'} {r : Reading D O} {r' : Reading D' P}
    {ν ν' μ μ'} (hr : OrchardLaw r ν μ) (hr' : OrchardLaw r' ν' μ')
    {A : X.farm.Crop} (ha : A.Minted _ W.current μ)
    {A' : X'.Crop} (ha' : A'.Minted _ W'.current μ')
    {b : I → _} {b' s v} (belt : Belt b b' s O P ν ν' v)
    {t t' k c} (h : Survey j r r' W.base W'.base W.view b b' s t t' k c) :
    v * t.cash A ≤ t'.cash A'

end OAI.NumberTheory.Langlands.LatticeModifications.Canteen
