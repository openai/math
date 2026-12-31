module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brocade.Maker
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Chronicle
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Trait.ClipTag
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Flare
public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Moss

/-!
# Amber API: terminal flare, single issue

For actual trace, using a flare, the `Fret` criterion pairs WT
on the given coefficient with the complementary coefficient of
the center-class (`made`).

`Makes` now speaks of realization of the whole flare creator.
We also give a single-depth variant (`Issues`), including a
version (`BlueAmber`) for “shallow” geometry: make the same
creator, but use *bare* prices and a different normal polynomial,
not necessarily monic.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG AG.Space Filter

variable {R : Roster} {S : Shape R}
  [ChowBM R.k] [Biv (Space R.k)] [Good (pt R.k)]
  [Orientation R.k]
  [MarkActionLaws R.p R.k R.n R.E]
  [ChainOrientation R.p R.k R.n R.E] [TileOrientation R.p R.k R.n R.E]
  [WTProgram R]

namespace Shape.Flare

variable (f : S.Flare)

/-- Coefficient of the center class at auxiliary multi-degree e. -/
def made (e : f.base.profile.Aux → ℕ) : Corr R.p R.k [] f.base.profile.word :=
  f.base.a.imprint R.p R.k (f.graphCoeff e)

structure Amber : Prop where
  makes (A : Ordnance S) {σ : Type} [Finite σ] (d : Dial S σ) (c : f.Seal A.D) :
    A.Usable → A.Epoch → d.Valid →
    f.toBrocade.Makes A d c f.m f.maker f.base.i f.made
  fret (A : Ordnance S) {σ : Type} [Finite σ] (d : Dial S σ) (c : f.Seal A.D) :
    A.Usable → A.Epoch → d.Valid →
    f.toBrocade.Fret A d c f.m f.seer f.base.i f.made f.scale

end Shape.Flare

namespace Brocade

variable {σ : Type} [Finite σ]
    (m : Brocade S) (A : Ordnance S) (d : Dial S σ) (c : m.Seal A.D)
    (j : ℕ) (p : Regalia S.Panel)

variable (i : R.I) (made : ((S.profile i).Aux → ℕ) → Corr R.p R.k [] (S.profile i).word)

/-- Realize evaluations on a plaque creator at a single depth. -/
def Issues (n : ℕ+) :=
  ∀ u, d.Lifts u →
  ∀ (U : Set A.D.Stone), A.D.Coin U →
  ∀ (hs : A.D.plaques.diagram ⁻¹' U ∈ A.D.plaques.small),
  ∀ᶠ X : A.Rig in atTop, ∃ v w s,
    let g : A.Award d := ⟨X,v,w,s⟩
    g.Valid n ∧ g.Star p u ∧ m.Prices c n U g.X g.fee ∧
      ∀ μ, (A.alcove d).Trusted μ →
        g.inspect μ = ∑ e ∈ Finset.Iic (S.profile i).dim, WTProgram.run A d i j e μ
          (MarkCH.act A.D.wtRep (made e) (MarkCH.std A.D.wtRep (A.D.plaques.chip hs)))

omit [Orientation R.k] [ChainOrientation R.p R.k R.n R.E] [TileOrientation R.p R.k R.n R.E] in
lemma makes_iff :
    m.Makes A d c j p i made ↔ ∀ n, m.Issues A d c j p i made n :=
  ⟨fun h n u hu U hc hs => h u hu U hc hs n, fun h u hu U hc hs n => h n u hu U hc hs⟩

end Brocade

/-- A single-depth bare invoice for the creator fee of a flare.
Prices come from the bare chronicle; the normal polynomial need
not be monic here. -/
def Shape.Flare.BlueAmber (f : S.Flare) (k : f.base.Chronicle) :=
  ∀ (A : Ordnance S) {σ : Type} [Finite σ] (d : Dial S σ) (n : ℕ+),
    A.T.Clips n → A.N = .exactOnly S → A.D.Portrait → A.Epoch → d.Valid →
    k.market.Issues A d () f.m (f.base.ermine.weave f.graph) f.base.i f.made n

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
