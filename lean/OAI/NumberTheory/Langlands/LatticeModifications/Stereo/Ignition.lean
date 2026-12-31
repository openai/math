module

public import OAI.NumberTheory.Langlands.LatticeModifications.Morn
public import OAI.NumberTheory.Langlands.LatticeModifications.Fitting
public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Route
public import OAI.NumberTheory.Langlands.UFrame.Epoch

/-!
# Ignition
Evidence that the pair sticker clears the pointwise wage tests
through epochs of a given campaign. This will be used to earn the same
invoice in two campaigns.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stereo

open Almanac Anchor Supply Filter
variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape} {b : Banner l a}
  {I : Type} {U : UFrame I}
  {T : I → Terrain l (fun _ => a)} {s : I → Shipment}

variable (D : Daylight S) (f : Face) (P : Placard o b T s)

structure Flame (V : UFrame I) (t : Terrain l (fun _ => a)) (σ : ℝ) (r : Route I) : Prop
    extends P.Registered V r t where
  frame : Terrain.On V f r.A r.zoom
  dawnX (x : Fleck (venues T) b.x) : x.FirstLight V b.root →
    S.clock.Native o.p (a.order false) x.blot.w → (∀ i, σ ≤ x.blot.w i) →
    D.Morn V T t r.zoom r.X x b.j
  dawnY (x : Fleck (venues T) b.z) : x.FirstLight V b.root →
    S.clock.Native o.p (a.order false) x.blot.w → (∀ i, σ ≤ x.blot.w i) →
    D.Morn V T t r.zoom r.Y x b.j


def Ignition (z : I → Badge → ℕ) (E : U.Epoch) :=
  ∃ σ, (∀ i, σ < b.w i) ∧ ∀ᶠ i in U.f, ∀ t,
    Terrain.Climate (E.inn i) f T t → Terrain.Fits f t →
    ∃ X Y A, Flame D f P (E.inn i) t σ ⟨X,Y,A,z⟩


end OAI.NumberTheory.Langlands.LatticeModifications.Stereo
