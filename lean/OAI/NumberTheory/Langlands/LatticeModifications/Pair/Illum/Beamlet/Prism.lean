module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Lens.Iris

/-! Passive exposures on every aperture -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false
open DG _root_.CategoryTheory Probe
variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {F : Face} {m : f.records I}
variable {O : Objective (f.years I) U F m}
variable {g : Focus O} (r : Lens g) {a : O.Scope}

namespace Beamlet
variable {d : ℕ} (t : Beamlet O d) {x y : ℚ}

abbrev Allowed (a : O.Scope) (x : ℚ) := a.Allows (t.w x) (t.fee x)
abbrev asEye (h : t.Allowed a x) : a.Eye :=
  ⟨t.token x, t.calibr.rank _, h⟩

variable [Stock.StepLaw]

lemma pencilPassive (h : g.Films) (w : f.W.Inert)
    (hx : t.Allowed a x) (hy : t.Allowed a y) (d' : ln d x ⟶ ln d y) :
    let i := t.asEye hx
    let j := t.asEye hy
    let p := t.pencil.f.map d'
    (r.read i).hom ≫ₐ (g.gauge.beam p).app O.seed =
      (f.see U).map (Beamlet.lay r i j p) ≫ₐ (r.read j).hom :=
  r.passive (t.asEye hx) (t.asEye hy) h w (t.calibr.go d') (t.quiet d')

lemma pencilEdge {e : Spool f U} (k : Mount e g) (u : a.Open)
    (h : g.Films) (w : f.W.Inert)
    (hx : t.Allowed a x) (hy : t.Allowed a y) (d' : ln d x ⟶ ln d y) :
    let i := t.asEye hx
    let j := t.asEye hy
    let p := t.pencil.f.map d'
    let bus := (k.setup r u).hall.bus
    Bus.Edge (bus i) (bus j) (Beamlet.lay r i j p) (g.gauge.beam p) :=
  (k.setup r u).edge _ _ (t.pencilPassive r h w hx hy d')

end Beamlet

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
