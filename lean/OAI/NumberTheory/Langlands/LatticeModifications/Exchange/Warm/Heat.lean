module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.PartyParty

/-!
# Triple-deal criterion: warm up via positivity

The game uses a paid X hall `x` against ordinary Y.
Bring in deals with a second (bare) X and also a paid Y.
A runner identifies the plain terms of the trial with
observations in that second X hall. The paid Y observations map
into the ordinary ones, reaching the trial cut. Positivity of the
deals will supply the tightness needed for a trial, without handling
its exactness cost tests directly.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Warm

open CategoryTheory.Langlands

open Pair Party
open scoped Ac

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {M ι : Type} {x : Hall S} {y : Hall S} {xb : Hall S} {yp : Hall S}
  {τ σ : Type} {d : τ → ℕ} {p : Panel d} {dv : σ → ℕ} {q : Panel dv}

/-- One good test on a mosaic (only the comparison and exactness needed). -/
structure Ski (mx : Mosaic x q) (t : q.Test) : Prop where
  pass (k j i) :
    Bus.Edge (x.bus (mx.tile (t.pt i))) (x.bus (mx.tile (t.pt j)))
      (mx.printArrow t k j i) (mx.edge t k j i)
  exact (Z : x.cat.ac) : (∀ a, (x.atom a).Pos Z) →
    ExactChain (fun k => bipro.matrix (fun j i => (mx.edge t k j i).app Z))

def base (t : q.Test) : t.Layer 0 :=
  ⟨fun _ => false, by change t.wt _ = 0; simp [Panel.Test.wt]⟩

structure Runner (x : Hall S) (ι : Type) (mx : Mosaic xb q) (t : q.Test) where
  plain (k) : t.Layer k → x.ix
  mount (k) (i : t.Layer k) :
    IsoA (xb.wire (mx.tile (t.pt i))) (x.wire (plain k i))
  pos (k : ℕ) : ι → ℂ
  paid (k) : t.Layer (k+1) → x.ix
  step (k) (i : t.Layer (k+1)) : Mor (x.wire (paid k i)) (x.wire (plain (k+1) i))

variable {t : q.Test} {mx : Mosaic xb q}

namespace Runner

variable (r : Runner x ι mx t)

abbrev chain : Chain x ι where
  I := t.Layer
  base := base t
  plain := r.plain
  edge k j i :=
    (r.mount k i).inv ≫ₐ mx.printArrow t k j i ≫ₐ (r.mount (k+1) j).hom
  pos := r.pos
  paid := r.paid
  step := r.step

abbrev gate (g : Gate (mx.tile (t.pt (base t)))) : Gate (r.chain.plain 0 r.chain.base) where
  input := g.input
  battery := g.battery
  f := g.f ≫ₐ g.battery ◁ₐ (r.mount 0 (base t)).hom

end Runner

/-- Positive deals for the two auxiliary configurations.
The game deal used here is before batching. -/
structure Heat [GeneralizedBooleanAlgebra M] (g : Game x y M ι)
    (r : Runner x ι mx t) (m : BoothCuts y p)
    (bare : Deal y xb M) (plus : Deal yp xb M)
    (up : Mosaic yp p)
    (i : ∀ j, Mor (yp.wire (up.tile j)) (y.wire (m.mosaic.tile j))) : Prop where
  bare_good : ∃ bank, bare.batch.Good bank
  plus_good : ∃ bank, plus.batch.Good bank
  xtest : Ski mx t
  ytest (s : p.Test) : Ski up s
  image (j) : (i j).range = m.cut j
  edge (s : p.Test) (k z j) :
    i (s.pt j) ≫ₐ m.mosaic.printArrow s k z j =
      up.printArrow s k z j ≫ₐ i (s.pt z)
  login (j k a ω) :
    (y.wire (m.mosaic.tile j) ◁ₐ (r.mount k a).hom).pull
      (g.d.ker (m.mosaic.tile j) (r.plain k a) ω) =
        bare.ker (m.mosaic.tile j) (mx.tile (t.pt a)) ω
  enroll (j k a ω) :
    (i j ⊗ₐ (r.mount k a).hom).pull
      (g.d.ker (m.mosaic.tile j) (r.plain k a) ω) =
        plus.ker (up.tile j) (mx.tile (t.pt a)) ω

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Warm
