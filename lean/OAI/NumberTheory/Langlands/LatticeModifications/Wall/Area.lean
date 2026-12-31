module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Crop.Gathers.Gather
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Tithe
public import OAI.NumberTheory.Langlands.AG.ECy.Push
public import OAI.NumberTheory.Langlands.AG.VDivR.BoundedBy

/-!
# Gathering domains in a mint
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

variable {R : Roster} {S : Shape R} {O : Layer S}
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k]

namespace Farm

/-- Special-fibre equidimensionality (auxiliary input in the tube argument). -/
def SpecialPure (M : Farm O) (d : ℕ) : Prop :=
  ∀ x : M.special.space.Pt, IsMin x → HasDim x (O.fdim d)

/-- The cycle of the selected deposit. -/
abbrev slice (M : Farm O) (d : ℕ) (θ : M.Current d) (s : M.special.gd.Pixel) :
    ECy s.space (O.fdim d) :=
  ECy.part s.inc (M.deposit d θ)

namespace Crop

variable {M : Farm O}

/-- Rows corresponding to a closed selection. -/
def Marks (C : M.Crop) (I : Finset C.ι) (s : M.special.gd.Pixel) : Prop :=
  ∀ i x, ptMap M.spIncl x = (C.row i).center → (i ∈ I ↔ x ∈ s.set)

/-- Properties of a selection marking rows (we also allow lower components). -/
structure Area (C : M.Crop) (I : Finset C.ι) (s : M.special.gd.Pixel)
    (d : ℕ) (θ : M.Current d) (μ : O.Tax) : Prop where
  marks : C.Marks I s
  stage : Cup.Stage O.spAct.gd s.gd (s.inc ≫ M.special.map)
  cart : Cup.Cart s.map
  dim : DimLE s.space (O.fdim d)
  effective : ECy.Effective (M.slice d θ s)
  agrees : ∀ x ∈ s.set, HasDim x (O.fdim d) →
    ECy.coeff x (ECy.push s.inc (M.slice d θ s)) =
      ECy.coeff x (M.deposit d θ)
  cost (ls) (hl : ls.length = d) :
    ∑ i ∈ I, C.mass ls i =
      μ.cup.app s.gd (s.inc ≫ M.special.map) (ls.map (EPicR.pull s.map))
        (M.slice d θ s) / d.factorial

/-- Properties of the gathered area. -/
structure Patch (C : M.Crop) (I : Finset C.ι) (s : M.special.gd.Pixel)
    (d : ℕ) (θ : M.Current d) (μ : O.Tax) : Prop extends C.Area I s d θ μ where
  gathers : C.Gathers I s
  whole : ∀ x, x ∈ s.set → ∃ T ∈ irreducibleComponents _, x ∈ T ∧ T ⊆ s.set
  pure : ∀ x : s.space.Pt, IsMin x → HasDim x (O.fdim d)

end Crop
end Farm

/-- Areas interface. -/
class AreaAPI (R : Roster) [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] :
    Prop where
  area {S : Shape R} {O : Layer S} {M : Farm O} {C : M.Crop} {d : ℕ}
    {θ : M.Current d} {μ : O.Tax} (h : C.Minted d θ μ) {I : Finset C.ι} {s : M.special.gd.Pixel}
    (hm : C.Marks I s) : C.Area I s d θ μ
  gather {S : Shape R} {O : Layer S} {M : Farm O} {C : M.Crop} {d : ℕ}
    {θ : M.Current d} {μ : O.Tax} (h : C.Minted d θ μ) (I : Finset C.ι) :
    ∃ s, C.Gathers I s
  patch {S : Shape R} {O : Layer S} {M : Farm O} {C : M.Crop} {d : ℕ}
    {θ : M.Current d} {μ : O.Tax} (h : C.Minted d θ μ) {I : Finset C.ι} {s : M.special.gd.Pixel}
    (hg : C.Gathers I s) : C.Patch I s d θ μ
  bounded {S : Shape R} {O : Layer S} {M : Farm O} {C : M.Crop} {d : ℕ}
    {θ : M.Current d} {μ : O.Tax} (h : C.Minted d θ μ) (hp : M.SpecialPure d)
    {I : Finset C.ι} {s : M.special.gd.Pixel} (hg : C.Gathers I s)
    (v : VDivR M.param) (hn : ∀ i, i ∉ I → (C.row i).eval v ≤ 0) :
    VDivR.BoundedBy v (ptMap M.spIncl '' s.set)
  /-- A touching test cannot beat all the rows above its center. -/
  dominant {S : Shape R} {O : Layer S} {M : Farm O} {C : M.Crop} {d : ℕ}
    {θ : M.Current d} {μ : O.Tax} (h : C.Minted d θ μ) (hp : M.SpecialPure d)
    (t : M.param.Touch) (v : VDivR M.param) :
    ∃ i, (C.row i).center ⤳ t.center ∧ t.eval v ≤ (C.row i).eval v

alias Farm.Crop.Minted.bounded := AreaAPI.bounded
alias Farm.Crop.Minted.area := AreaAPI.area
alias Farm.Crop.Minted.patch := AreaAPI.patch
alias Farm.Crop.Minted.gather := AreaAPI.gather
alias Farm.Crop.Minted.dominant := AreaAPI.dominant

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
