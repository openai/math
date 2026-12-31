module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hubcap
public import OAI.NumberTheory.Langlands.LatticeModifications.Prism

/-!
# Postage

A ticket enlarges a footprint, retaining a fastest badge, to achieve
full payment and approximate sensing. A mail law lets us buy a ticket,
at any yaw in the annuity range, for anchored, normalized footprints.
Single-party counterpart of a pilot.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Beacon

open Terrain

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {B : Backdrop} {I : Type} [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  (o : Beacon B I) {l : S.Scope o.p}

structure Ticket {y} (T : I → Terrain l y) (t : Terrain l y) (U : UFrame I)
    (z : I → Badge → ℕ) (A : Badges) {j} (f : Fleck (fun i => (T i).venue) j)
    (u η : ℝ) (W : Badges) : Prop where
  sub : A ⊆ W
  slots : W.slots = A.slots
  flight : Flight U W Badge.chip (fun i => (lens (z i)).micro)
  fast : ∃ a ∈ A, Fastest U z W a
  valid : (land T t z).Valid U W
  paid : ∃ hc, ∀ v : Viewport U, v.Macro → ∀ d > 0,
    (o.lease T t z W f).Paid hc v d u
  sensor : ∃ K, (o.lease T t z W f).job.Small U u K η ∧
    (o.lease T t z W f).job.Strong U u K ∧
    (o.lease T t z W f).job.Captures U u K η

variable (l)

def Mail (D : Daylight S) : Prop :=
  ∀ {y} {U : UFrame I} {T : I → Terrain l y} {t z A j}
    {f : Fleck (fun i => (T i).venue) j} {a u : ℝ},
    D.Morn U T t z A f a → Anchored U T t A f → Normalized U z A → u ∈ Set.Ioo 0 a →
    ∀ η > 0, ∃ W, o.Ticket T t U z A f u η W

end OAI.NumberTheory.Langlands.LatticeModifications.Point.Beacon
