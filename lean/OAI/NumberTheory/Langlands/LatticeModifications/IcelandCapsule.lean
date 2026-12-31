module

public import OAI.NumberTheory.Langlands.LatticeModifications.Welcome
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Compass
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Open
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Deal
public import OAI.NumberTheory.Langlands.LatticeModifications.Tramline.Boarding
public import OAI.NumberTheory.Langlands.LatticeModifications.Tramline.Ray
public import OAI.NumberTheory.Langlands.LatticeModifications.Cryos.Squall
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Anchor
import OAI.NumberTheory.Langlands.LatticeModifications.Tramline.Ticket

/-!
# Acceleration comparison and charge presentations at vertex
Using the repeated faster systems, at this grid on either side.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iceland
open Supply ArithmeticIntersections Arith Solo Exchange Borealis Tramline
open DG Pair Illum Cryos

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S} [Reamp.{0}] [Serre.Available.{0}] [Db.Law]
  {I : Type} {U : UFrame I} (H : Plaza.Station W U)

variable {e : H.spool} {F : Face} {wide : PIT.Qty → Prop} {X : Bare e F H.recd .full wide}

/-- Reload lamp readings are literally the ones of this Hall,
at eyes and at the box of any Boarding. -/
lemma lamps (x : Bare e F H.recd .full wide) (b : H.star.A U) :
    (∀ i, Pair.Flash.lamp (a := x.setup.eye i) b = (x.hall.atom i).run b) ∧
    (∀ i, (x.hall.atom i).run b = x.mount.read x.lens i.p i.live b) ∧
    ∀ {n} (g : Boarding x n),
      Pair.Flash.lamp (a := x.setup.box g.band g.p.budget) b =
        (x.hall.batch.atom g.booth.box).run b :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

section
variable {n : ℕ} (g : Boarding X n)

abbrev device := X.setup.motor g.band g.p.budget g.price

variable {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]

abbrev directions (j : TFun N H.star.H) :=
  Calibration.dir (X.mount.invite (j.seq (.id _))) g.price

/-- Qualification to present charges by probes using this acceleration,
in direction space via j. -/
structure Mission (v : Throttle g.station X.O.future (fun _ ↦ device H g))
    (j : TFun N H.star.H) : Prop where
  /-- Ingredients for probe presentations. -/
  grade : j.HC →
    Wick (device H g) (directions H g j) ∧
    Rekindling (device H g).action (device H g).price (directions H g j)
  /-- The actual direction presentations. Indeed using the very charges h. -/
  presents {M : Ac.{0}} [Tensor M] [Abel M] [Measured M] [TensorMeasured M]
      {i : TFun M H.star.H} {χ h L} :
    Bora H.star .full H.P.ask F H.P.face H.i i χ h → i.HC →
    Budgeted X.O.venue.P χ h g.fee L →
    v.Presents (fun _ ↦ directions H g j) χ h L

end

variable [BUP.Law] [U.CI] [VaporAPI H.star.H U]
variable (X)

abbrev Comparison :=
  Iceblink (H.star.accel .full H.P.ask F H.P.face H.i) X.mount X.lens X.isOpen

/-- Buy an acceleration once (per side).
Then: use the same repeated system at any grids.
Grade and charged presentations are available using
the resulting comparison at each such grid. -/
structure Embassy : Prop where
  comparison : Nonempty (Comparison H X)
  /-- This comparison, via any upright box Flash, thus including the one
  from enhancement at each eye.
  Take p directing it and use the indicated θ. -/
  flies (ice : Comparison H X)
      {n : ℕ} (g : Boarding X n) (hz : g.fee ∈ F.cone.tube)
      (fits : g.band.Fits g.p.budget g.price)
      {t : Pair.Flash ice.reel e.cast (X.setup.box g.band g.p.budget)} (up : t.Upright) :
    let v : Throttle g.station X.O.future (fun _ ↦ device H g) :=
      (ice.wired up hz fits).throttle
    v.Good ∧
    (∀ p, t.Directs p →
      ∀ b, (v.identify b (ice.reel.useRow b).pre (ice.rise b)).hom =
        (devicePlan U (fun _ ↦ device H g)).map _ _ (fun i ↦
          readBy (device H g).engine (Album.SetUp.thetaMap g.price p i) (b.rep i))) ∧
    Mission H g v (.id _) ∧
    Mission H g v H.p.seat.dress.m.wire

end OAI.NumberTheory.Langlands.LatticeModifications.Iceland

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cryos

open DG Supply Pair Illum _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Tramline

set_option autoImplicit false

/-- Budget suited to applying Embassy on a ray. -/
theorem Squall.ray [Serre.Available.{0}] [Db.Law]
    {I : Type} {U : UFrame I}
    {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
    {f : Starlight} {c : Seal.Mode} {A : f.S.Request}
    {F G : Face} {i : (f.S.theme I).Pad U} {j : TFun N f.H}
    {χ h n} (s : Squall f c A F G i j χ h n)
    (r : Ray F) (w : F.cone.Pos r.w) (q : ℚ) {z : ℂ} (hz : 0 < z.im) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℚ, 1 ≤ t →
      Budgeted (f.bare U F i.data c).venue.P χ h (r.price t q z) (B / (t : ℝ) ^ n) := by
  obtain ⟨K, hk, sub, a⟩ := r.compact_tube w q hz
  obtain ⟨B, hB, co⟩ := s.2 K hk sub
  refine ⟨_, hB, fun t ht ↦ ?_⟩
  obtain ⟨x, hx, e⟩ := a t ht
  rw [← e]
  exact co x hx _ (by exact_mod_cast ht)

end OAI.NumberTheory.Langlands.LatticeModifications.Cryos
