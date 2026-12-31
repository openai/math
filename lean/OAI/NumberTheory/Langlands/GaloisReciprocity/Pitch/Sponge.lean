module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.BakeAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.API
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.EnvelopePort

/-!
# A sponge

Intermediate criterion for baking, purely emitter-oriented.
Physical envelope for Gr with slot and window scene ports. Travel,
gate compatibility and static backing. No reversal or chamber geometry
is referenced; those dependencies are in the application checking this
criterion.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open Gr ArithmeticIntersections Fwd.Delivery
open scoped Ac

variable {I : Type} {U : UFrame I} {g : I → Geo} {κ : ∀ i, Skyview (g i)}
    {r : Recipe U g κ} {A : I → Base} [∀ i, (A i).Valid]
    {V : ∀ i, View (A i)}

theorem crumb_small : crumb ≤ 0.54 := by norm_num [crumb]

/-- Larger bandwidth. -/
abbrev wideCrumb (X : Crumb) := X.relax crumb_small

def Recipe.Y (r : Recipe U g κ) (i : I) :=
  ((g i).F.board.adjoin (r.y i) (r.D i)).toScore

structure Sponge (r : Recipe U g κ) (V : ∀ i, View (A i)) where
  E : Envelope V
  k : ℝ → ℝ
  dry (w : ℝ) (X : Crumb) (i : I) : r.dCut X i → (V i).Cut w
  wet (w : ℝ) (X : Crumb) (W : Window) (i : I) :
    r.wCut X W i → (V i).Win w W.p W.a W.b

namespace Sponge
variable (s : Sponge r V)

abbrev D (w X) (x : ∀ i, r.dCut X i) (i) := s.dry w X i (x i)
abbrev G (w X W) (x : ∀ i, r.wCut X W i) (i) := s.wet w X W i (x i)

def row (w X) (m : r.Script) (z) := s.D w X fun i => (r.dRead X m i).ge z
def reel (w X W j) (m : r.Script) (z) :=
  s.G w X W fun i => (r.wRead X W j m i).ge z

/-- Compatibility of script levels, in physical views. -/
structure Travel (m : r.Script) (z : ℝ) : Prop where
  larger {w} {X Y : Crumb} : X.mass < w → Y.mass < w → X ≤ Y →
    ∀ᶠ i in U.f, s.row w X m z i ≤ s.row w Y m z i
  rad (p) {u w} {X : Crumb} : X.mass < u → u ≤ w →
    ∀ᶠ i in U.f, ((V i).radG p u w).push (s.row w X m z i) ≤ s.row u X m z i
  largerWet {w} {X Y : Crumb} (W : Window) (j) :
    openSky U g W.p → X.mass < w → Y.mass < w → X ≤ Y →
    ∀ᶠ i in U.f, s.reel w X W j m z i ≤ s.reel w Y W j m z i
  cross {w} {X Y : Crumb} (W : Window) (j) {k} :
    openSky U g W.p → X.mass < w → Y.mass < w → Cross W.p k Y X W.a W.b →
    ∀ᶠ i in U.f, s.reel w X W j m z i ≤ s.reel w Y W (j+k) m z i
  away {q u w} {X : Crumb} (W : Window) (j) :
    openSky U g W.p → X.mass < u → u ≤ w → q ≠ W.p →
    ∀ᶠ i in U.f, (((A i).P.reduce W.p W.a W.b).map ((V i).rad q u w)).push
      (s.reel w X W j m z i) ≤ s.reel u X W j m z i
  slide {w} {X : Crumb} {p a b e f} (h k j) :
    openSky U g p → X.mass < w → a ≤ e → b ≤ f →
    ∀ᶠ i in U.f, (((A i).prime p).slide a b e f ((V i).T w).obj).push
      (s.reel w X ⟨p,a,b,h⟩ j m z i) ≤
      s.reel w X ⟨p,e,f,k⟩ j m z i
  move {w} {X : Crumb} {p a b e f} (h k j) (eq : Arith.width a b = Arith.width e f) :
    openSky U g p → X.mass < w →
    ∀ᶠ i in U.f, ((A i).prime p).translate eq ((V i).T w).obj
      (s.reel w X ⟨p,a,b,h⟩ j m z i) ≤
      s.reel w X ⟨p,e,f,k⟩ j m z i

/-- Payload to transfer a proxy. -/
structure Cheap (w : ℝ) (X : Crumb) (m : r.Script) (z ε C : ℝ)
    (y : ∀ i, r.dCut X i) : Prop where
  ceiling : Ceiling U V w (s.D w X y) (s.k C * tariff w X)
  near : ∀ᶠ i in U.f, rdist ((r.dRead X m i).ge z) (y i) ≤ ε
  wet (W : Window) : openSky U g W.p →
    ∀ᶠ i in U.f,
      (V i).c * rdist (s.reel w X W 0 m z i)
        ((V i).sp w W.p W.a W.b (s.D w X y i)) ≤ W.len * (ε * X.mass)

/-- Given a pressure-preserving gate and width, have a
pressure-preserving inverse pair of arrows realizing it. -/
structure Turn (f : r.Gate) (w : ℝ) (a b : Arrows V w w) : Prop where
  admits : s.E.Admits U w w a
  back : s.E.Admits U w w b
  inv : ∀ᶠ i in U.f, a i ≫ₐ b i = aid _ ∧ b i ≫ₐ a i = aid _
  dry {X : Crumb} : X.mass < w → ∀ᶠ i in U.f, ∀ x,
    (((V i).T w).map ((V i).T w) (a i)).push (s.dry w X i x) =
      s.dry w X i ((r.dStage X i).push (r.port f i) x)
  wet {X : Crumb} {W : Window} : X.mass < w → openSky U g W.p → ∀ᶠ i in U.f, ∀ x,
    (((A i).P.reduce W.p W.a W.b).map (a i)).push (s.wet w X W i x) =
      s.wet w X W i ((r.wStage X W i).push (r.port f i) x)

/-- Static backing payload. -/
structure Backs (d : ∀ i, (g i).S.Cut (r.label i))
    (h : ∀ w i, (V i).Cut w) : Prop where
  clear {w} : 0 ≤ w → Ceiling U V w (h w) 0
  rank {w} : 0 ≤ w → ∀ᶠ i in U.f, (V i).c * rk (h w i) = rk (d i) * w
  rad (p) {u w} : 0 ≤ u → u ≤ w → ∀ᶠ i in U.f, ((V i).radG p u w).push (h w i) ≤ h u i
  finite {w} {X : Crumb} : X.mass < w →
    ∃ H, Ceiling U V w (s.D w X (fun i => (r.dStage X i).st (d i))) H
  dry {w} {X : Crumb} : X.mass < w →
    ∀ᶠ i in U.f, s.dry w X i ((r.dStage X i).st (d i)) ≤ h w i
  wet {w} {X : Crumb} {W : Window} : X.mass < w → openSky U g W.p →
    ∀ᶠ i in U.f, s.wet w X W i ((r.wStage X W i).st (d i)) ≤ (V i).sp w W.p W.a W.b (h w i)

structure Valid : Prop where
  good : ∀ᶠ i in U.f, (V i).Good
  env : s.E.Valid U r.Y
  dry {w} {X : Crumb} : X.mass < w →
    s.E.DryPort U r.Y w (wideCrumb X) (r.dBase X) (s.dry w X)
  wet {w} {X : Crumb} {W : Window} : X.mass < w → openSky U g W.p →
    s.E.WetPort U r.Y w W.p W.a W.b (wideCrumb X) (r.wBase X W) (s.wet w X W)
  travel (m z) : s.Travel m z
  pos {C} : 0 < C → 0 < s.k C
  cheap {w} {X : Crumb} {m z ε C} : X.mass < w → 0 < C → r.Stub X m z ε C →
    ∃ y, s.Cheap w X m z ε C y
  turn {f w} : r.Fixed f → 0 < w → ∃ a b, s.Turn f w a b
  backs (d) : ∃ h, s.Backs d h

end Sponge

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
