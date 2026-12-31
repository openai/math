module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis.Bivouac
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Seeing
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw

/-!
# Seeing the tester, for bare-slot grids
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tramline

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

open DG Emission Supply Lab Pair Pair.Illum Probe Exchange.Borealis

variable {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight} {U : UFrame I}
variable {e : Spool f U} {F : Face} {m : f.records I} {c : Seal.Mode} {wide : PIT.Qty → Prop}
variable (x : Bare e F m c wide)

local notation "S" => x.O.fol.studio.test
local notation "M" => x.focus.gauge.ink.metal

lemma tester_cone : (S).cone = orthant F := rfl

lemma tester_label (p : x.O.Token) : (S).label p = F.pack (x.O.w p) := rfl

theorem tester_valid [CastLaw] [DayLaw] {p s d}
    (age : (f.years I).Age U p s d F m) :
    x.O.fol.studio.Valid (orthant F) (F.light s) :=
  age.prod.valid

theorem look_display [CanvasLaw] {k}
    (v : x.O.fol.studio.Valid (orthant F) k) (vp : Perspective x.focus) :
    (M).Good ∧
    ∃ h, ∀ z ∈ (orthant F).tube, (x.O.venue.P.price z).Display
      (((S).venue (M).price h).P.price z) x.focus.gauge.look.h := by
  have y : x.focus.gauge.ink.Good 1 :=
    x.focus.ready.tails.toGood.withView vp.sharp.scale
  exact ⟨y.metal, (v.priced y).feasible,
    fun _ hz => DMap.shows_one.mp ((v.look c y).shows hz)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Tramline
