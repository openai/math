module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Stereoscope

/-! # Through an eyepiece

Like a stereoscope, but the stencil may be on the boundary. We also
work with an abacus stamp, as we want to use eyepieces to look through
entries with inventory scale change.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe Filter

open Supply PIT Emission XP
open scoped Ac


variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {t : Narrow x} {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}

-- Station composites.
set_option backward.isDefEq.lazyProjDelta false


variable {σ : Type} [Fintype σ] {d : σ → ℕ}

variable {G : Graph} (e : G.Map (x.scene U F m).seed)

structure Eyepiece (t : Narrow x) (a : ℚ) (d : σ → ℕ) where
  ab : Abacus (x.machine m) Idle (Line ℚ d)
  s : Stencil σ F
  tag : Line ℚ d → Entry I ℚ
  width i : (tag i).width = (ab.ruler.tag i).width
  zero i : (tag i).yaw = 0
  s' : Stencil σ (Option F)
  route u : s'.route u = railPath F (s.route u)
  cal : (Ruler.mk ab.ruler.reel tag).Calibrated (t.bill U F a m).edict s'
  scale : ℝ
  place : ab.Placed (bare x U F m) scale e

namespace Eyepiece

variable (t a)

def jaw : Graph where
  Obj := G.Obj × ℚ
  edge u v := (t.scene U F a m).seed.edge
    (atYaw t U F a m (e.obj u.1) u.2) (atYaw t U F a m (e.obj v.1) v.2)

def clasp : G.Map (jaw t a e) where
  obj w := (w,0)
  map f := (t.entrance U F a m).map (e.map f)

def endow : (jaw t a e).Map (t.scene U F a m).seed where
  obj u := atYaw t U F a m (e.obj u.1) u.2
  map f := f

def tooth (w : G.Obj) {y} (hy : 0 ≤ y) :
    (jaw t a e).edge (w,y) ((clasp t a e).obj w) :=
  ease t U F a m _ hy

variable {t a e} (k : Eyepiece e t a d)

abbrev pay : Abacus (x.machine m) ℚ (Line ℚ d) :=
  ⟨k.ab.stamp,k.ab.ruler.reel,k.tag⟩

abbrev bareRoll := (k.ab.roll (bare x U F m)).pre e

abbrev paidRoll := (k.pay.roll (t.bill U F a m)).pre (endow t a e)

lemma valid : k.pay.Valid (t.bill U F a m) k.s' k.scale (endow t a e) where
  calibrated := k.cal
  pos := k.place.pos
  scaled := k.place.scaled
  packet := k.place.packet
  seed u := k.place.seed u.1

end Eyepiece
end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
