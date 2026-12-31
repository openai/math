module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LintelOrchard
public import OAI.NumberTheory.Langlands.LatticeModifications.Lintel.Bounty

/-!
# Localizing vertical charges
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lintel
open AG Space _root_.CategoryTheory MeasureTheory Wall

variable {R : Roster} {S : Shape R} {O : Layer S} {D : Setting R}
  {I : Type}

/-- Stroke lies above an orchard. -/
structure Planted (M : Farm O) (s : Cup.Stroke M.gd)
    (b : I → Badge S (baseAlg R.k)) : Prop where
  vertical : Vertical (M := M) s
  orchard : Orchard b O.level
  contains :
    ptMap M.spIncl ⁻¹' s.zeros ⊆
      ptMap M.special.base ⁻¹' (⋃ i, (b i).canopy O.level)

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k]
  [Good (pt R.k)] [ChernAPI R.k]

/-- For charges supported on an orchard the vertical charge
is a sum of averages of numbers obtained on local slices.
This conclusion is for any given combs.
-/
class HarvestAPI (S : Shape R) : Prop where
  receipts {O : Layer S} [NeZero O.level] {D : Setting R} {r : Reading D O} {ν μ}
    (hr : OrchardLaw r ν μ) {M : Farm O} {f : M.space ⟶ O.space} {m : ℤ}
    (hf : LiesOver M f m)
    {I : Type} [Fintype I] {b : I → Badge S (baseAlg R.k)}
    {s : Cup.Stroke M.gd} (hs : Planted M s b)
    {c : ∀ i, Comb ((b i).low O.level)}
    (hc : ∀ i, (c i).Sound ((b i).twigs O.level))
    (hc' : ∀ i, (c i).Oriented)
    {ls : List M.special.gd.lineR} (hl : ∀ x ∈ ls, x ∈ Cup.port _)
    (hm : m = S.overhead O.level + ls.length)
    {n : ℤ} (hn : n = m+1) (θ : ECy M.space n) :
    ∃ g : I → LocallyConstant D.Stone ℝ,
      bounty μ M m θ s ls = ∑ i, ν (g i) / R.Haar.real (b i).stabilizer ∧
      (∀ i d j, j ∈ (b i).stabilizer → g i (MulOpposite.op j • d) = g i d) ∧
      ∀ i d, Receipt M f θ s ls
        (O.spIncl.app (r.lands (b i) d)) (c i) (g i d)

end OAI.NumberTheory.Langlands.LatticeModifications.Lintel
