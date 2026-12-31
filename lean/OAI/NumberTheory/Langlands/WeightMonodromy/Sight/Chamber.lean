module

public import OAI.NumberTheory.Langlands.Panel
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Diagram
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Trial

/-!
# Viewing windows through a panel

A passive system comes with distinguished cuts for page readings
and with a gate action. The slab, including these cuts, is realized in
the panel on the image of an object (a window in the diagram).

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

/-- Distinguished page cuts and gates in a passive system.

For each page point (or certain special ones, e.g. coordinate axes with
either sign), threshold and window, we can designate a cut to be
represented by the page slice.
-/
structure Signals (Ω : Type) (X : GradeSys) where
  pull (e : Equiv.Perm Ω) (w : PosReal) : X.win w → X.win w
  mark (z : BookPoint Ω) (t : ℝ) (w : PosReal) : X.win w → Prop

variable {Ω : Type} {C D : Ac} [Abel C] [Measured C] [Abel D] [Measured D]
variable {X S : GradeSys} {G : Type} {H : ℝ}

/-- View through a panel. -/
structure View (P : Panel Ω C D) (M : Signals Ω X) (L : Lens X S G H)
    (w : PosReal) (o : C) where
  showCut : RankHom (S.win w) (Sb (P.J o))
  scale : showCut.scale = len C o
  slice {z t x} (hx : M.mark z t w x) : showCut (L.plain.copy w x) = P.slice o z t
  gate (e x) : showCut (L.plain.copy w (M.pull e w x)) =
    ((P.gate e).app o).hom.push (showCut (L.plain.copy w x))

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight

/-!
## Local view on the restriction diagram

At a place with no address, at fixed horizontal position.
Spot agrees with actual emit range.

-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

open Restr

variable {Ω : Type} {C D : Ac} [Abel C] [Measured C] [Abel D] [Measured D]
variable {X S : GradeSys} {A G : Type} {H : ℝ}

/-- Realization on a local diagram. -/
structure Plate (P : Panel Ω C D) (M : Signals Ω X) (L : Lens X S G H)
    (D₀ : PlaceDiagram C A G) (x : A → ℝ) where
  view (a : ℝ) (w : PosReal) : View P M L w (D₀.slab x a (a+w))
  spot (a w m) : (view a w).showCut (L.spot m w) =
    (P.J.map ((D₀.emit 0 m.order m.band x).seg a (a+w))).range

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight

/-!
## Sight at a place

Here relative to a passive system, signals and bank. Later specialized
to passive EN geometry with chip action.

-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

open ArithmeticGeometry.Langlands.Adic Restr

variable {p : ℕ} [Fact p.Prime]
variable {A G : Type} [Fintype A] [Mul G]
variable {Ω : Type} {C D : Ac} [Abel C] [Measured C] [Abel D] [Measured D]
variable {X : GradeSys} {Key : Drift p → Type*}

/-- Chamber on a local diagram with panel, over a specified passive system. -/
structure Chamber (P : Panel Ω C D) (loc : PlaceDiagram C A G) (x : A → ℝ)
    (M : Signals Ω X) (ρ : Gp p → G) (bank : Bank X Key) where
  S : GradeSys.{0}
  lens : Lens X S G (width x)
  plate : Plate P M lens loc x
  jensen : lens.Jensen ρ bank

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
