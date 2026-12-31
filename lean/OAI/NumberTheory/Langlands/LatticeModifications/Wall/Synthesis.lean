module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AmberFlare
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crest
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.StockAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Radium

/-!
# Synthesis criteria for Amber

`AmberAPI`: two layers of certification.

* `Twilled`: bare chronicle at one depth -- get Folded, also the creation
  formula of WT on bare prices (`Issues`) for a braid.
* `Laced`: all depths + upgrade to a possibly smaller price and
  lifted annihilator (via `Inset`, a condition on costs) and, on the
  trace side, specified polynomial identities on these prices
  (`Crested`) or be in a case where we won't need the full identities
  (`Clear`). Then `Amber`: WT creation and trace formulas for those
  prices.

Here bare refers only to pricing. E.g. `Issues` does not require
the creator to be using an unmarked graph.

Also a convenience lemma `stocked` for `AmberStockAPI` under Glimmer;
neither the API nor its application requires the trade rule, so it
can be used e.g. to set up trade.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

variable (R : Roster)
    [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)]
    [JetOrientation R.p R.k R.n R.E] [MarkerOrientation R.p R.k R.n R.E]
    [ChainOrientation R.p R.k R.n R.E] [TileOrientation R.p R.k R.n R.E]
    [ReelBase R] [ReelLegend R]

namespace Shape

variable {R} {S : Shape R} {c : S.Center}

lemma Center.Latch.Glimmer.stocked [AmberStockAPI R]
    {T : Trait S} {n : ℕ+} {L : c.Latch T n}
    (g : L.Glimmer) {A : Ordnance S} (b : A.Body) (p : A.D.Portrait) :
    L.Stocked A :=
  AmberStockAPI.stock L (fun h k => let ⟨v,_⟩ := g.sight h k; ⟨v⟩) A b p

/-- Inputs on the bare chronicle at a given depth. -/
structure Center.Chronicle.Twilled (k : c.Chronicle) (A : Ordnance S) (n : ℕ+) : Prop where
  listed : k.Listed A.T n
  loose : (k.latch _ _ listed).M.Loose A.N
  glimmer : (k.latch _ _ listed).Glimmer
  trade : k.market.Trade A () n

namespace Flare
variable (f : S.Flare)

/-- The special case without auxiliary panels where middle-degree
reports automatically have the right shape, without a general criterion
for identifying polynomials at a trimmed component. -/
structure Clear : Prop where
  noAux : S.NoAux
  graphCoeff : f.graphCoeff 0 = 1
  seer : f.seer = f.base.ermine
  scale : f.scale = f.base.a.selfScalar

/-- Upgrade inputs for the unlimited-depth result. -/
def Laced (k : f.base.Chronicle) (B : Regalia S.Panel) :=
  ∀ (A : Ordnance S), A.Usable → A.Epoch →
    ∀ c : f.Seal A.D, ∀ n : ℕ+,
      k.Twilled A n ∧ f.toBrocade.Trade A c n ∧
      ∀ {σ : Type} [Finite σ] (d : Dial S σ), d.Valid → ∀ u, d.Lifts u →
        f.toBrocade.Inset k.market A d () c n u B ∧
        (f.Clear ∨ f.Crested A d c n u f.base.readTint)

end Flare
end Shape

variable [MarkActionLaws R.p R.k R.n R.E] [WTProgram R]

class AmberAPI : Prop where
  folded {S : Shape R} {c : S.Center} {k : c.Chronicle}
    {A : Ordnance S} {n : ℕ+} {σ : Type} [Finite σ] {d : Dial S σ} {u} :
    k.Twilled A n → A.D.Portrait → A.Epoch → d.Valid → d.Lifts u →
      k.market.Folded A d () n c.ermine u
  issues {S : Shape R} {f : S.Flare} {k : f.base.Chronicle} {B}
    {A : Ordnance S} {n : ℕ+} {σ : Type} [Finite σ] {d : Dial S σ} :
    f.Braided B → k.Twilled A n → A.D.Portrait → A.Epoch → d.Valid →
      k.market.Issues A d () f.m (f.base.ermine.weave f.graph) f.base.i f.made n
  amber {S : Shape R} {f : S.Flare} {k : f.base.Chronicle} {B} :
    f.Braided B → f.Laced k B → f.Amber

variable {R}
lemma Shape.Flare.Braided.blueAmber [AmberAPI R] {S : Shape R}
    {f : S.Flare} {k : f.base.Chronicle} {B} (h : f.Braided B)
    (s : ∀ (A : Ordnance S) n, A.T.Clips n → A.N = .exactOnly S →
      A.D.Portrait → A.Epoch → k.Twilled A n) :
    f.BlueAmber k := by
  intro A σ _ d n clips exactOnly portrait epoch dv
  exact AmberAPI.issues h (s A n clips exactOnly portrait epoch) portrait epoch dv

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
