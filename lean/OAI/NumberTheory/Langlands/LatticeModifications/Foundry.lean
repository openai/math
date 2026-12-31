module

public import OAI.NumberTheory.Langlands.LatticeModifications.CostumeTour
public import OAI.NumberTheory.Langlands.LatticeModifications.Glaze
public import OAI.NumberTheory.Langlands.LatticeModifications.Quote
public import OAI.NumberTheory.Langlands.LatticeModifications.Fuel
public import OAI.NumberTheory.Langlands.Spec
public import OAI.NumberTheory.Langlands.WireOp

/-!
# Costuming the arithmetic script

* `Foundry`: global data for dressing the arithmetic actors. The book
  is the dual of the ordinary library, padded by a strong book called
  a Ribbon (for calibration and projection batteries). There is
  another battery used to pad signed grains.
* `Tailor`: armor settings and specializations. Plus charts.
* `Key`: a positive kernel is the specialization of the arithmetic cut,
  whiskered by the ribbon.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac
open Supply Dust

variable {F : Type} [Field F] [NumberField F]

abbrev Backdrop.fuel (B : Backdrop) (S : FieldSetup F) : Fuel :=
  ⟨S.clock.totalDim, B.gears⟩

structure Foundry (B : Backdrop) (S : FieldSetup F) where
  rank : B.N.op → ℝ
  src (X : B.N.op) : Spigot X
  aux : ℝ → B.N.op
  ribbon : Book B.N.op Sigil
  battery : B.N.op

variable {B : Backdrop} {S : FieldSetup F} (g : Foundry B S)

namespace Foundry

abbrev lib := (B.lib S).op.tensor g.ribbon

abbrev furnace : Furnace B.N.op := ⟨g.lib, g.src⟩

@[instance_reducible]
def costumer : Costumer B.N.op :=
  ⟨g.rank, g.src, fun T => g.furnace.padded T.badgeZoom g.battery, g.aux⟩

abbrev mill := g.costumer.mill


variable (W : WireSys B.N)

abbrev raw (r : (B.script S W).Record) (A : Badges) :
    W.op.pred ((g.mill r.tray).b.v A) :=
  W.op.ten.cyl _ (W.toOp _ (r.plan (A.withZoom r.tray.badgeZoom)))

structure Ready : Prop where
  on : g.costumer.On
  library (w) : (B.lib S).Strong w
  ribbon (w) : g.ribbon.Strong w
  calibration (w) : g.rank (g.ribbon.v w) = (B.fuel S).ribbon w

end Foundry

/-- Raw placement into a year actor (all views). -/
structure Tailor (W : WireSys B.N) where
  a : Armor
  wire : TFun B.N.op a.B.N
  seed : a.B.S.Region
  test : a.B.S.Region
  special (v : a.View) : W.op.Spec ((a.port v).pull wire).sys

variable {W : WireSys B.N}

/-- A single choice of family of fabrication recipes. -/
structure Foundry.Shop where
  glaze : g.costumer.Glaze
  chart0 {W : WireSys B.N} (x : Tailor W) (r : (B.script S W).Record) :
    Chart (g.mill r.tray) x.wire


abbrev Foundry.Shop.chart {g} (s : Foundry.Shop (B := B) (S := S) g)
    (x : Tailor W) (r : (B.script S W).Record) : Chart (g.mill r.tray) x.wire :=
  s.chart0 { x with seed := ⊥, test := ⊥ } r

namespace Tailor

variable {g} (x : Tailor W)

abbrev port (v : x.a.View) := (x.a.port v).pull x.wire

@[instance_reducible]
def actor (s : g.Shop) : Costume g.costumer (B.script S W) where
  a := x.a
  wire := x.wire
  seed := x.seed
  test := x.test
  chart := s.chart x


end Tailor

namespace Foundry

variable (W)

def nulls {ι : Type} [Fintype ι] (r : (B.script S W).Record)
    (H) (A : ι → Badges) : W.op.pred (bipro fun j => (g.mill r.tray).term (A j) H) :=
  Finset.univ.inf fun i => W.op.pre (bipro.proj _ i)
    (W.op.ten.cyl _ (g.raw W r (A i)))

def ink (r : (B.script S W).Record) (c : Cell Badge) :
    W.op.pred (((g.mill r.tray).cell c).col) :=
  W.op.pre ((g.mill r.tray).cell c).d (g.nulls W r c.G (fun i : Pair c.G => c.A ∪ i.j))

end Foundry

namespace Tailor

variable {g} (x : Tailor W)

/-- Conditions for a fabrication. -/
structure Key (s : g.Shop) : Prop where
  shiny : (x.actor s).Shiny s.glaze
  ker v r (A : Badges) : r.Sound → A ⊆ r.tray.badges →
    (x.port v).tag (((x.a.eye v).eval.map ((s.chart x r).π A)).ker) =
      (x.special v).sp (g.raw W r A)
  mark v r (c : Cell Badge) : r.Sound → c.Fits r.tray.badges →
    (x.port v).tag ((x.actor s).blot v r c) = (x.special v).sp (g.ink W r c)

end Tailor
end OAI.NumberTheory.Langlands.LatticeModifications
