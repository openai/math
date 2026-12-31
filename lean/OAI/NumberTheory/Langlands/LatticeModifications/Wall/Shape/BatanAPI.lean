module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Buzzer
public import OAI.NumberTheory.Langlands.AG.VReal
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TrimArena
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Hrz
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cotangent
public import OAI.NumberTheory.Langlands.AG.ChowSegre

/-!
# Batan: panel calibration on arena

For the nominal degree calculations via the exhibit theorem.
Links three forms:
* raw: coin actions and width price on the framed matrix atlas;
* trim: equivariant bundles on the jet atlas;
* arena: classes on the product of chains and auxiliary spaces.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

open _root_.CategoryTheory AG Space

variable {R : Roster} (S : Shape R)
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [ChainOrientation R.p R.k R.n R.E] [Good (pt R.k)] [ChernAPI R.k]


structure Batan where
  E : S.Panel → QC S.arena
  X : S.Panel → RA S.arena
  rank (j) : (E j).HasRank ((S.profile j.1).panelDim j.2)
  nil (j) : X j ^ ((S.profile j.1).panelDim j.2 + 1) = 0
  segre (j) :
    (segreDual (E j)).map RA.of.toRingHom *
      (1 + PowerSeries.C (X j) * PowerSeries.X) ^ ((S.profile j.1).panelDim j.2 + 1) = 1
  top : RA.area S.arenaOrient (∏ j, X j ^ ((S.profile j.1).panelDim j.2)) = 1
  trimE : S.Panel → EQC (S.street 1)
  trimPrice : (S.Panel → ℝ) → EPicR (S.street 1)
  leaveE (j) : (trimE j).val ≅ (QC.pull (S.leave 1)).obj (E j)
  leavePrice (w) : (S.street 1).stain (trimPrice w) =
    RA.pull (S.leave 1) (∑ j, S.signed w j • X j)
  bridgeE {l : ℕ∞} (h : S.Fits 1 l) (j) :
    (EQC.pull (S.bridgeMap h)).obj (trimE j) ≅
      (EQC.pull (S.forgetMap h.le)).obj (S.cotangent j).eqc
  bridgePrice {l : ℕ∞} (h : S.Fits 1 l) (w) :
    GD.linePull (S.bridgeMap h) (trimPrice w) =
      GD.linePull (S.forgetMap h.le) (S.widthPrice w)

class BatanLaw : Prop where
  exists_batan : S.RankOne → Nonempty S.Batan

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
