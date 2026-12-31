module

public import OAI.NumberTheory.Langlands.LatticeModifications.Daylight.CircleX
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Beacon
public import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Roof
public import OAI.NumberTheory.Langlands.LatticeModifications.Prism
public import OAI.NumberTheory.Langlands.LatticeModifications.Perennial

/-!
# Daylight physics for arbitrary chips

* `Daylight.MornX` is a purely geometric hypothesis. Like `Morn`,
  but need not form a terrain and no mildness is assumed.
* `TicketX` is a unary posted offer, certifying charge and sensing on
  a bigger word (with chips and phase fixed).
* `Beacon.Light` provides point physics; when essentially scoreless and
  good tickets are available it gives full awards.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {I : Type}

namespace Daylight

variable {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}

structure MornX (D : Daylight S) (U : UFrame I) (r : Station I l y)
    (A : Badges) {j} (f : Fleck r.v j) (a : ℝ) : Prop where
  valid : r.Valid U A
  season : (r.v0.quake j).InSeason
  ordinary : (y j).Ordinary
  slots : A.slots = {j}
  native : S.clock.Native p ((y j).order false) f.blot.w
  lets : D.LetsX U r.s0 r.x A f a

variable {D : Daylight S} {U : UFrame I} {r : Station I l y}
  {A : Badges} {j} {f : Fleck r.v j} {a : ℝ} (m : D.MornX U r A f a)
include m

lemma MornX.firstLight : ∃ x, f.FirstLight U x :=
  let ⟨_,_,_,k,_⟩ := m.lets; ⟨_,k⟩

lemma MornX.slot_mem : j ∈ A.slots := by simp [m.slots]

lemma MornX.nonempty : A.Nonempty :=
  let ⟨b,hb,_⟩ := Finset.mem_image.mp m.slot_mem; ⟨b,hb⟩

end Daylight

namespace Point.Beacon

variable {B : Backdrop} [GenericKit.{0}] [VelocityKit.{0}]
  (o : Beacon B I) {l : S.Scope o.p} {y : ℕ → S.QuakeShape}

abbrev capX (r : Station I l y) (A : Badges) := r.capsule o.vox B.gears ⊤ A

abbrev leaseX (r : Station I l y) (A : Badges) {j} (f : Fleck r.v j) :=
  r.lease A f (o.capX r A)

variable [Serre.Available.{0}]

structure TicketX (r : Station I l y) (U : UFrame I)
    (A : Badges) {j} (f : Fleck r.v j) (u η : ℝ) (W : Badges) : Prop where
  sub : A ⊆ W
  slots : W.slots = A.slots
  flight : Flight U W r.x r.micro
  fast : ∃ a ∈ A, FastestChip U W r.x (fun b i => r.micro i b) a
  valid : r.Valid U W
  paid : ∃ hc, ∀ v : Viewport U, v.Macro → ∀ d > 0,
    (o.leaseX r W f).Paid hc v d u
  sensor : ∃ K, (o.leaseX r W f).job.Small U u K η ∧
    (o.leaseX r W f).job.Strong U u K ∧
    (o.leaseX r W f).job.Captures U u K η

variable (l)

structure RayLaw (D : Daylight S) : Prop where
  valid {y : ℕ → S.QuakeShape} {U : UFrame I} {r : Station I l y} {A} [U.CI] :
    r.Valid U A → (o.capX r A).Valid U
  roof {y : ℕ → S.QuakeShape} {U : UFrame I} {r : Station I l y} {A j}
    {f : Fleck r.v j} {x} {v : Viewport U} [U.CI] (h : r.Valid U A) :
    (y j).Ordinary → A.slots = {j} →
    S.clock.Native o.p ((y j).order false) f.blot.w → f.FirstLight U x →
    v.Macro → (o.leaseX r A f).Roof (valid h) v
  shallow {y : ℕ → S.QuakeShape} {U : UFrame I} {r : Station I l y} {A j}
    {f : Fleck r.v j} {a u} [U.CI] (m : D.MornX U r A f a) :
    u ∈ Set.Ioo 0 a →
    ∃ v : Viewport U, v.width = 1 ∧ ∃ d > 0,
      (o.leaseX r A f).Paid (valid m.valid) v d u

structure Light (D : Daylight S) : Prop extends o.RayLaw l D where
  settled {y : ℕ → S.QuakeShape} {U : UFrame I} {r : Station I l y} {A j}
    {f : Fleck r.v j} {a}
    (m : D.MornX U r A f a) (score0 : r.s0.score = 0) (score : ∀ i, (r.s i).score = 0)
    (post : ∀ u ∈ Set.Ioo 0 a, ∀ η > 0, ∃ W, o.TicketX r U A f u η W) :
    ∃ hc : (o.capX r A).Valid U, (o.leaseX r A f).Settled hc a

end Point.Beacon
end OAI.NumberTheory.Langlands.LatticeModifications
