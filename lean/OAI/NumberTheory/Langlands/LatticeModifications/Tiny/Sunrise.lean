module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Kiosk
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Votive

/-!
# Positive receipt

Numerical input for the Tiny comparison: a probe in the X horizontal
direction on the seeds, read back at high vertices. Besides objects
we need arrows: only one representative per seed or packet arrow
and vertex.

The receipt is used with a paid reader on yaw zero, so referring to
the desideratum that a kiosk's bare horizontal *price* should match
doesn't require a specific syntax of bare epochs or gauges here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny
set_option autoImplicit false

open Supply PIT Peak Wall Filter Topology

variable {r : Roster} {I : Type} {S : Shape r} {B : Machine I}
  {x y : Pod S B} {v : Arena S B}

open Rees DG _root_.CategoryTheory

variable (x) (w : Kiosk B)

/-- A packet probe along X horizontals. -/
structure Road (σ : Type) where
  d : σ → ℕ
  f : Probe.Line ℚ d ⥤ x.edict.Packet

variable {x} {σ : Type}

abbrev Road.Line (a : Road x σ) := Probe.Line ℚ a.d

structure Road.Good (a : Road x σ) : Prop where
  add : a.f.Additive
  koszul (q i) {h : ℚ} (hh : 0 ≤ h) :
    x.test.null (Cube.tot (Probe.koszul a.d q i hh ⋙ a.f))
  yaw (t) : (a.f.obj t).val.tag.yaw = 0
  rank (t) : x.test.rank (a.f.obj t) = 1

variable (a : Road x σ) (R : Reader B x.P.Yaw)

def Road.post (s : w.Seed) (t : a.Line) :=
  w.wx x s (a.f.obj t)

abbrev Road.opened (s : w.Seed) (t : a.Line) :=
  x.F.White (a.post w s t).tag.width

/-- Receipt over the positive range. -/
structure Receipt (N : Mint R.heart)
    (g : Enh (cpx w.Seed) (Probe.cat ℚ a.d N.metal.C)) where
  iso (s : w.Seed) (t) (_ : a.opened w s t) :
    (Probe.lines (g.ob ((cpx.ι _).obj s))).obj t ≅
      N.up.obj (R.obj (a.post w s t))
  seed {s s' : w.Seed} (f : s ⟶ s') (nf : f ≠ 0) (t) (u u') :
    ∃ σ : w.hedge.Arrow s.grain s'.grain, Kiosk.Represents σ f ∧
      ((Probe.panel ℚ a.d _).obj t).map (g.h.map ((cpx.ι _).map f)) ≫ (iso s' t u').hom =
      (iso s t u).hom ≫ N.up.map
        (R.map (a.post w s t) (a.post w s' t)
          ((σ.shoot.mx.wl w.left.batch).wr (a.f.obj t).val.box))
  line (s : w.Seed) {t t' : a.Line} (f : t ⟶ t') (u u') :
    ∃ m, x.edict.program.Go false (a.f.obj t).val (a.f.obj t').val m ∧
      x.edict.program.arrow _ _ m = a.f.map f ∧
      (Probe.lines (g.ob ((cpx.ι _).obj s))).map f ≫ (iso s t' u').hom =
      (iso s t u).hom ≫ N.up.map
        (R.map (a.post w s t) (a.post w s t') (m.wl (w.left.batch.mul s.grain.box)))

variable [Probe.PricingAPI]

def hear {σ : Type} [Fintype σ] (a : Road x σ) (N : Metal) (c : N.price.Complete)
    (g : Enh (cpx w.Seed) (Probe.cat ℚ a.d N.C)) : Hear (cpx w.Seed) :=
  fun z x => (Probe.price a.d ⟨N.price, c⟩ (fun _ => z)).fare (g.ob x)

/-- Width in the supplementary probe, using H and the individual H + e_i. -/
def fan (x : Pod S B) (u : Option x.F → ℚ) : Qty :=
  x.F.extend (fun i => (∑ j, u j) * x.H i + u (some i))

/-- Both
* 1-dimensional road observation at *some* good metal, with excerpt realization;
* supplementary probe through the same packets along a coordinate axis.
  Directions chosen so by moving through the other coordinates one can
  compare arbitrary-width observations at high points to observations
  of width a multiple of H, from both sides.

No matching of the two receipt arrows (or even road arrows) here. -/
def Sunrise (x : Pod S B) (w : Kiosk B) (R : Reader B x.P.Yaw)
    (inp : ℂ → Lab.Fare) (X : Diag seq (cpx w.Seed)) : Prop :=
  ∃ (a : Road x Unit) (d : Road x (Option x.F)), a.Good ∧ d.Good ∧
    (∀ t, (a.f.obj t).val.tag.width = t.level () • x.F.extend x.H) ∧
    (∀ t, (d.f.obj t).val.tag.width = fan x t.level) ∧
    (∀ t, d.f.obj (Probe.bundle _ (fun j => j.elim (t.level ()) (fun _ => 0))) = a.f.obj t) ∧
    ∃ (N : Mint R.heart) (b : N.Good 1), ∃ g h,
      Nonempty (Receipt w a R N g) ∧
      Nonempty (Receipt w d R N h) ∧
      Realizes (hear w a _ b.metal.complete g) X inp

def SunReady (x : Pod S B) (w : Kiosk B) (R : Reader B x.P.Yaw)
    (f : Hear (cpx w.Seed)) : Prop :=
  ∀ X inp, Realizes f X inp → Sunrise x w R inp X

end OAI.NumberTheory.Langlands.LatticeModifications.Tiny
