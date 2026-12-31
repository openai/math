module

public import OAI.NumberTheory.Langlands.LatticeModifications.Soaked
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Beacon
public import OAI.NumberTheory.Langlands.LatticeModifications.TerrainWax
public import OAI.NumberTheory.Langlands.LatticeModifications.Fitting
public import OAI.NumberTheory.Langlands.LatticeModifications.Legend.Patch

/-!
# Unary fiscal policy for shallow lease payment

See `Daylight.Beaming.Warmth`: by the roof bound it's enough to approach rent using
well fees, e.g. at slightly increased speeds.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter Terrain
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

namespace Point.Beacon

variable {I : Type} {B : Backdrop} [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]

/-- The specific Era activation needed for shallow lease awards.
The patch is to be taken from the common Census. -/
def Patrician (o : Beacon B I) {l : S.Scope o.p} (patch : Legend.Patch l) : Prop :=
  ∀ {y : ℕ → S.QuakeShape} {U : UFrame I} {T : I → Terrain l y} {t z A j}
    [U.CI], A.slots = {j} →
    Climate U A.face T t → Terrain.On U A.face A z → Fits A.face t →
    ∀ hc : (cap o T t z A).Valid U,
    ∀ {P : Province l}, patch.OpenAt (P.legend y j) t.venue →
    ∀ {e}, 0 ≤ e → P.O.weak (t.sched.pigment A) e →
    ∀ {v : Viewport U}, v.width = 1 →
      let r := land T t z
      rk (((cap o T t z A).book hc v).book.surface.env
        (r.Home U A) (P.claim r U A j e)) = P.O.pay (t.sched.pigment A) e

end Point.Beacon

lemma Blot.continuousAt_pay (b : Blot S) (hw : ∀ i, 0 < b.w i) (a : ℝ) :
    ContinuousAt (fun w => ∫ s in (0:ℝ)..a, {b with w}.rent s) b.w := by
  simp only [Blot.integral_rent, Blot.area]
  refine ContinuousAt.div continuousAt_const (g := fun w => {b with w}.jac) ?_ ?_
  · exact (continuous_finsetProd _ (fun i _ => (continuous_apply i).pow _)).continuousAt
  · exact (b.jac_pos hw).ne'

namespace Outpost

variable {B : Backdrop} [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]

/-- Fixed-outpost version. -/
def Patrician (o : Outpost B) {l : S.Scope o.p} (patch : Legend.Patch l) : Prop :=
  ∀ {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I} {T : I → Terrain l y} {t z A j}
    [U.CI], A.slots = {j} →
    Climate U A.face T t → Terrain.On U A.face A z → Fits A.face t →
    ∀ hc : (cap o T t z A).Valid U,
    ∀ {P : Province l}, patch.OpenAt (P.legend y j) t.venue →
    ∀ {e}, 0 ≤ e → P.O.weak (t.sched.pigment A) e →
    ∀ {v : Viewport U}, v.width = 1 →
      let r := land T t z
      rk (((cap o T t z A).book hc v).book.surface.env
        (r.Home U A) (P.claim r U A j e)) = P.O.pay (t.sched.pigment A) e

lemma patrician_const_iff {o : Outpost B} {l : S.Scope o.p} {patch : Legend.Patch l} :
    (∀ I, (Point.Beacon.const I o).Patrician patch) ↔ o.Patrician patch :=
  ⟨fun h => (@fun y I => @h I y), fun h I => (@fun y => @h y I)⟩

end Outpost
end OAI.NumberTheory.Langlands.LatticeModifications
