module

public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Gauge.Good.Ready
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Tuner
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Stove

/-!
# A one-direction Sweep.Sonar at a studio gauge

Choose a pencil, and the lab must admit the indicated unit-slot
direction. Listening to the resulting sonar agrees with operating
the gauge on the pencil packet.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stamen
open Sweep DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane Probe
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {ι : Type} {U : Studio ι} {L : Lab ι} {m : Seal.Mode} {K : Heart} {d : ℕ}
    {σ : Lab.Stencil Unit ι}

abbrev hall (U : Studio ι) (L m) := (U.stage L).sec m

abbrev rackDial (U : Studio ι) (L : Lab ι) (m : Seal.Mode) (σ : Lab.Stencil Unit ι) : Dial :=
  ⟨_, fun z => (hall U L m).P.price (σ.route (here z))⟩

abbrev tuner (g : U.Gauge L m K) (σ : Lab.Stencil Unit ι) :
    Tuner (rackDial U L m σ) U.test g.Y.metal.C :=
  ⟨σ,g.look⟩

abbrev rayPacket (P : U.test.Pencil (one d) σ) (x : ℚ) :=
  P.f.obj (bundle (one d) (pt x))

variable {g : U.Gauge L m K}

abbrev drum (q : g.Good) : Drum g.Y.metal.C :=
  ⟨_, q.tails.metal.complete⟩

variable [CanvasLaw] (q : g.Good) (P : U.test.Pencil (one d) σ)

abbrev sonar : Sonar d (rackDial U L m σ) :=
  (tuner g σ).sonar (drum q) P

def Interior (L : Lab ι) (σ : Lab.Stencil Unit ι) :=
  ∀ z, σ.route (here z) ∈ L.tube

lemma truePrice {b : ℕ} (v : U.Valid L b) (inside : Interior L σ) :
    (sonar q P).TruePrice := by
  let := CanvasLaw.piano
  refine Tuner.Reads.truePrice (tuner g σ) (D := drum q) (d := d) ⟨⟨P⟩,⟨_,v.rich⟩,fun z => v.inside (inside z),
    (v.priced q.ink).feasible, fun z => by
      have h := DMap.shows_one.mp ((v.look m q.ink).shows (inside z))
      exact h⟩ P

open Functor

def listening (x : ℚ) :
    g.atEye (rayPacket P x) ≅ (sonar q P).listenAt x :=
  let f := U.test.atPacket g.Y.metal.C (rayPacket P x)
  let v := vert g.Y.metal.C (Probe.corner (one d) (pt x))
  Iso.trans
    (isoWhiskerLeft g.look.h f.hArr.symm ≪≫ (DMap.hComp _ _).symm)
    (eqToIso (congrArg DMap.h ((tuner g σ).hear P x (drum q)).symm) ≪≫
      DMap.hComp (sonar q P).see v.arr ≪≫ isoWhiskerLeft _ v.hArr)

def calibrate (x : ℚ) :
    AI (g.Γ (rayPacket P x)) (Bulb.receipt (s := sonar q P) g.Y.H0 x) where
  app a := g.Y.H0.iso (acIso ((listening q P x).app a))
  natural := by
    intro _ _ f
    change g.Y.H0.map _ ≫ₐ g.Y.H0.map _ = g.Y.H0.map _ ≫ₐ g.Y.H0.map _
    erw [← AF.map_seq, ← AF.map_seq]
    exact congrArg _ ((listening q P x).hom.naturality f)

end OAI.NumberTheory.Langlands.LatticeModifications.Stamen
