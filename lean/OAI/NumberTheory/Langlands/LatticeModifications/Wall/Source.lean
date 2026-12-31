module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Signal
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Layer.Still
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AxlePlumb
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LintelOrchard
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Button
public import OAI.NumberTheory.Langlands.AG.Ideal

/-!
# A uniform source for shallow well pricing

Pre-energy specification combining:
* a shelf with all readings and aperture (no energy statements)
* one sliced realization, with precise minimum readings on the plumb
  and dry vanishing off the label window
* a uniform fount for the wide wells allowing radical comparisons of
  detector strength, across arbitrary settings, traits, depths.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open Ordnance AG Space _root_.CategoryTheory Filter

variable {R : Roster} {S : Shape R}

namespace Ordnance
variable {A : Ordnance S}

/-- One chosen badge gives precise valuation formulas for all labels. -/
structure Sprinkler (b : Basin A.D S) (g : Badge S R.home)
    (X : A.Rig) (d : VDivR X.farm.param) : Prop where
  coast : g.coast = b.y
  orchard : Orchard (fun _ : Unit => g) X.O.level
  supported : X.farm.supp d ⊆ ptMap X.farm.special.base ⁻¹' g.canopy X.O.level
  dry (i : A.D.Stone) (hi : i ∉ A.D.plaques.extend b.U)
    (V : ValEnv R.k) (x : X.M.space V.R)
    (ht : X.farm.param.val x ≠ 0)
    (hc : V.center (X.M.map.app x) = Axle.spot (X.O.spIncl.app (X.r.lands g i))) :
    VDivR.eval V x ht d = 0
  wet (i : A.D.Stone) (hi : i ∈ A.D.plaques.extend b.U)
    (V : ValEnv R.k) (x : X.M.space V.R)
    (ht : X.farm.param.val x ≠ 0)
    (hc : V.center (X.M.map.app x) = Axle.spot (X.O.spIncl.app (X.r.lands g i)))
    (z : R.meadow S.Rung V.R)
    (hz : V.center z = Axle.spot (Axle.zero S))
    (he : X.O.base.app (X.M.map.app x) = (S.forget le_top).app (g.plumb.app z))
    (r : ℝ) :
    r ≤ VDivR.eval V x ht d ↔
      r ≤ (b.cap / A.depth) * V.val (V.ι (X.farm.param.val x)) ∧
      ∀ j, core.proj R.p V.R (z j) ≠ 0 →
        r * b.w.rung j ≤ V.val (V.ι (core.proj R.p V.R (z j)))

def beacon (A : Ordnance S) (y : S.Coast) : Basin A.D S :=
  ⟨y, .const 1, A.ceiling, Set.univ⟩

end Ordnance

/-- A witness space over the plain layer, to compare detector strength
uniformly. For convenience includes a dominating factor D. -/
structure Fount (b : Badge S R.home) (l : ℕ) where
  X : Space R.k
  f : X ⟶ (Layer.plain S l).space
  I : QIdeal X
  D : ℝ

namespace Fount
variable {b : Badge S R.home} {l : ℕ} (W : Fount b l)
structure Valid : Prop where
  chart : Charted W.X
  fg : W.I.FG
  pos : 0 < W.D
  time : W.I.vanishing ⊆ ptMap W.f ⁻¹' (Layer.plain S l).genericᶜ
  covers : ptMap W.f ⁻¹' ((Layer.plain S l).genericᶜ ∩
      ptMap (Layer.plain S l).base ⁻¹' b.canopy l) ⊆ W.I.vanishing

def Streams {A : Ordnance S} (p : A.Birch) : Prop :=
  ∀ᶠ Y in atTop,
    ∃ d, p.tells Y d (A.beacon b.coast) ∧
    ∃ high : l ≤ Y.O.level, ∀ y : Y.farm.param.Touch,
      ∃ x : W.X y.A.R,
        W.f.app x = (Y.O.forgetPlain high).map.app (Y.M.map.app y.x) ∧
        y.A.vIdeal (W.I.val x) ≤ W.D * y.eval d

end Fount

/-- Fixed choices. -/
structure Founts (S : Shape R) where
  atLevel (b : Badge S R.home) (l : ℕ) (pos : 0 < l)
    (orchard : Orchard (fun _ : Unit => b) l) : Fount b l

def Founts.Valid (W : Founts S) : Prop :=
  ∀ b l pos orchard, (W.atLevel b l pos orchard).Valid

namespace Ordnance.Birch
variable {A : Ordnance S}

structure Source (p : Birch A) (a : Aperture S) (W : Founts S) : Prop where
  issues {b : Basin A.D S} : b.Valid → b.Mild A.ceiling →
    ∀ᶠ X in atTop, ∃ d, p.tells X d b
  valid {X d b} : p.tells X d b → b.Valid
  mild {X d b} : p.tells X d b → b.Mild A.ceiling
  pull {X d b} : p.tells X d b → ∀ {Y} (g : X.Arrow Y), p.tells Y (g.transplant.fee d) b
  eff {X d b} : p.tells X d b → VDivR.Eff d
  range {X d b} : p.tells X d b →
    ∀ y : X.farm.param.Touch, A.depth * y.eval d ∈ Set.Icc 0 b.cap
  localizes {X d b f c} : p.tells X d b → p.tells X f c → b.Independent c →
    Disjoint (X.farm.supp d) (X.farm.supp f)
  read {X d b} : p.tells X d b →
    ∀ {F} {C : Scene S F} {t}, A.Active C t →
      ∀ (x : C.Strings) (i), X.M.read X.r t x i d = b.stoneHeight x i
  aperture {X} {I : Type} [Fintype I] {l : Lot X I} (fresh : l.Fresh p)
    (y) (same : ∀ i, (l.basin i).y = y) (nonneg : ∀ i, 0 ≤ l.slope i)
    (small : ∀ i j k, l.slope i ≤ a.rate y * (l.basin i).w j k) :
    X.farm.hrz S.principal - X.farm.cl l.bill ∈ X.farm.special.gd.weak
  mirrors : p.Mirrors
  slice {X d b} : p.tells X d b → ∃ g, Sprinkler b g X d
  stream (b l pos orchard) : (W.atLevel b l pos orchard).Streams p

end Ordnance.Birch

class SourceAPI (S : Shape R) : Prop where
  supply : (∃ A : Ordnance S, A.Tuned) →
    ∃ (a : Aperture S) (W : Founts S), W.Valid ∧
      ∀ (A : Ordnance S), A.Tuned → A.Epoch → ∃ p : A.Birch, p.Source a W

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
