module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BrookeCurrent
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BrookeRise
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Pier
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FarmTransfer
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallLedger
public import OAI.NumberTheory.Langlands.AG.Cup.Shift

/-!
# Charges over excursions

Main interface for payloads.

Given `W : M.Skiff P` and `h : W.Valid`, use under `[BrookeAPI R]`:

* `h.facts`: geometry formulas, in particular vertical deposit/cap identities,
  locality, symmetry, generic evaluation.
* `h.nominal`: total charge on readouts from any Pier (the raw nominal cost,
  times the layer-to-raw mass factor).
* `h.preserves`: conservation with every old fee valuation test.

All normalizations use effective dimension factorial.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

section

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]

/-- Refined conservation by center. -/
def Brooke.Clipped {S : Shape R} {O O' : Layer S} {M : Farm O} {N : Farm O'} {P : Payload R.k}
    (f : N.Map M) (W : M.Skiff P) (V : N.Skiff P) (μ : O.Tax) (ν : O'.Tax) : Prop :=
  let d := S.dim + P.dim
  ∀ (ls : List (EPicR M.special.gd)), ls.length = d →
    ∀ (s : Set M.special.space.Pt) (s' : Set N.special.space.Pt),
    (∀ y, HasDim y (O'.fdim d) → HasDim (ptMap f.special.map y) (O.fdim d) →
      (ptMap f.special.map y ∈ s ↔ y ∈ s')) →
    ν.cup.app N.special.gd N.special.map (ls.map (EPicR.pull f.special.gdMap))
      (ECy.clip s' (N.deposit d V.current)) =
    μ.cup.app M.special.gd M.special.map ls (ECy.clip s (M.deposit d W.current))

end

/-- Stock interface. -/
class BrookeAPI (R : Roster) [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)] :
    Prop extends TitheAPI R, RiseAPI R, PierAPI R where
  skiff {S : Shape R} {O : Layer S} {M : Farm O} {P : Payload R.k} {W : M.Skiff P} :
    W.Valid → W.Facts
  /-- Nominal charge formula. -/
  nominal {S : Shape R} {O : Layer S} {M : Farm O} {P : Payload R.k} {W : M.Skiff P}
    (h : W.Valid) {Y : P.Pier S O.level} (hy : Y.Valid) (a : W.Readout Y)
    {μ : O.Tax} {ν : Cup.Degree (S.gd O.level) (S.overhead O.level)}
    (hv : μ.Valid) (hn : ν.Valid) {c : ℝ}
    (hs : Cup.Shift ν μ (.etale O.spBase) c)
    (ls : List (EPicR Y.gd)) (hl : ls.length = S.dim + P.dim)
    (hp : ∀ x ∈ ls, x ∈ Cup.port Y.gd) :
    (W.revenue μ).yield (ls.map (EPicR.pull a.actor)) =
      c * ν.cup.app Y.gd Y.base ls Y.water / (S.dim + P.dim).factorial
  /-- Conservation across changes of layer and proper model. -/
  preserves {S : Shape R} {O O' : Layer S} {M : Farm O} {N : Farm O'} {P : Payload R.k}
    {W : M.Skiff P} {V : N.Skiff P}
    (h : W.Valid) (h' : V.Valid) (f : N.Map M) (he : f.layer.e = 1)
    (base : f.map ≫ W.base = V.base ≫ f.layer.map) (view : f.map ≫ W.view = V.view)
    {μ : O.Tax} {μ' : O'.Tax} (hv : μ.Valid) (hv' : μ'.Valid)
    {β : Op (S.forget f.layer.le)} (hb : S.RiseOp f.layer.le β)
    (hs : Cup.Shift μ μ' (f.layer.spTether β) 1)
    (r : ℝ) :
    f.transplant.Preserves r r (W.revenue μ) (V.revenue μ')
  clipped {S : Shape R} {O O' : Layer S} {M : Farm O} {N : Farm O'} {P : Payload R.k}
    {W : M.Skiff P} {V : N.Skiff P}
    (h : W.Valid) (h' : V.Valid) (f : N.Map M) (he : f.layer.e = 1)
    (base : f.map ≫ W.base = V.base ≫ f.layer.map) (view : f.map ≫ W.view = V.view)
    {μ : O.Tax} {μ' : O'.Tax} (hv : μ.Valid) (hv' : μ'.Valid)
    {β : Op (S.forget f.layer.le)} (hb : S.RiseOp f.layer.le β)
    (hs : Cup.Shift μ μ' (f.layer.spTether β) 1) :
    Brooke.Clipped f W V μ μ'

alias Farm.Skiff.Valid.clipped := BrookeAPI.clipped
alias Farm.Skiff.Valid.facts := BrookeAPI.skiff
alias Farm.Skiff.Valid.nominal := BrookeAPI.nominal
alias Farm.Skiff.Valid.preserves := BrookeAPI.preserves

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
