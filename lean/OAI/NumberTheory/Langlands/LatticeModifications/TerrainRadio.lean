module

public import OAI.NumberTheory.Langlands.LatticeModifications.TerrainFlash
public import OAI.NumberTheory.Langlands.LatticeModifications.Knob
public import OAI.NumberTheory.Langlands.LatticeModifications.VoltageFlags
public import OAI.NumberTheory.Langlands.WireSys.FlagSpec

/-!
# A radio at a raw year

Recipes for remote flags representing single (ripe) messages.
On a mission the remote flag has actual representatives as
**matched** flags; the detected signal and representative needn't
be identical, but, on trajectories in operating range, their
Gaussian difference flag has variance ≤ `buzz` times rate.

`Radio.along` keeps the same recipes when further specializing
the remote system (no promise on being live).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open Supply Rates Compression EN _root_.Filter
open scoped Ac

variable {F : Type} [Field F] [NumberField F]

abbrev Backdrop.Color (B : Backdrop) (W : WireSys B.N) [W.Complete] (A : Lab B.K) :=
  W.Flag (B.rep.wire A)

structure Radio (S : FieldSetup F) (B : Backdrop) (W : WireSys B.N) [W.Complete] (f : Face) where
  sing (m : Micro) (k : ℝ) (w : PosReal) (b : S.clock.Summand)
    {M : Lab finiteKit} (z : Msg (S.chassis.Ax b) Unit M) (r : Trigger S f) :
    B.Color W (B.rates w M)
  hum (m : Micro) (ι : Type) [Fintype ι] (w : PosReal) :
    B.Color W (B.rates w (m.spareLab ι))
  anchor (M : Lab finiteKit) (w : PosReal) : B.Color W (B.rates w M)

variable {S : FieldSetup F} {B : Backdrop} {W V : WireSys B.N}
  [W.Complete] [V.Complete] {f : Face}

def Radio.along (R : Radio S B W f) (g : W.Spec V) : Radio S B V f where
  sing m k w b _ z r := g.flag (R.sing m k w b z r)
  hum m ι _ w := g.flag (R.hum m ι w)
  anchor M w := g.flag (R.anchor M w)

variable [GenericKit.{0}] [VelocityKit.{0}]
  {o : Outpost B} {l : S.Scope o.p} {y : ℕ → S.QuakeShape}

abbrev Mission.Sync (x : Mission W o l y) {A} (p : B.Color W A)
    (q : x.I → B.Color o.sys A) := x.crossing.Matched x.U p q

abbrev Outpost.sound (o : Outpost B) {A : Lab B.K} (x : RayBeam (State o.geo A)) :
    B.Color o.sys A := o.vocal.pennant x

structure Radio.Live (R : Radio S B W f) (x : Mission W o l y) (c : x.Seat f) (N : ℝ) : Prop where
  valid : x.Valid
  sing {m : Micro} : N ≤ m.M →
    ∀ {b M k} {z : Msg (S.chassis.Ax b) Unit M}, RipeAt m k z →
    ∀ w r, ∃ p, x.Sync (R.sing m k w b z r) p ∧
      ∀ᶠ i in x.U.f, (r.path (c i) b).Hot k →
        (p i).Flutter (o.sound ((o.choir.sing m z (r.path (c i) b)).take w)) (m.buzz * w)
  hum (m ι) [Fintype ι] (w) :
    x.Sync (R.hum m ι w) (fun _ => o.sound ((m.hum ι).take w))
  anchor (M w) : x.Sync (R.anchor M w)
    (fun _ => o.sound ((RayBeam.anchors B.rates o.geo M).take w))

structure Outpost.Calibrated (o : Outpost B) (t : Tuner) (H : Geo finiteKit) : Prop where
  tuner : o.tuner = t
  same : SameConstants H (o.geo.pull (B.rates 1)) 1 1
  choir : o.choir.Valid
  vocal : o.vocal.Good

def QuietFrom (N : ℝ) : Prop := ∀ m : Micro, N ≤ m.M → m.Whisper

end OAI.NumberTheory.Langlands.LatticeModifications
