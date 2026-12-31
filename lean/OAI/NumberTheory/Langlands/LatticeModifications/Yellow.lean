module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Triumph
public import OAI.NumberTheory.Langlands.LatticeModifications.Notary.Stamper
public import OAI.NumberTheory.Langlands.LatticeModifications.Fitting

/-!
# Enlarge-and-delete interface

The enlarged word W has the same slots, the same badge zoom sequence,
and still an old badge is fastest. We require full payment in one session,
a common sensor of controlled rank there, capturing in that session.
(The other session supplies additional constraints on the sensor only.)

Goal for deletion: triumph and a peer lead downstairs.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Terrain

variable {I : Type}

abbrev Terrain.Fastest (U : UFrame I) (z : I → Badge → ℕ) (W : Badges) (a : Badge) :=
  FastestChip U W Badge.chip (fun b i => (lens (z i)).micro b) a

namespace Notary.Claim

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {B : Backdrop} {T : I → WireSys B.N}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  (U : UFrame I) (z : I → Badge → ℕ) (A : Badges) (p q : Claim S T)

structure Gloss : Prop where
  live : p.run.Live U p.limit z A
  climate : Climate (p.run.during U) A.face p.run.site p.limit
  fits : Terrain.Fits A.face p.limit

structure Pilot (η : ℝ) (W : Badges) : Prop where
  sub : A ⊆ W
  slots : W.slots = A.slots
  flight : Flight U W Badge.chip (fun i => (lens (z i)).micro)
  fast : ∃ a ∈ A, Fastest U z W a
  first : p.Gloss U z W
  second : q.Gloss U z W
  paid : ∃ hc, ∀ v : Viewport (p.run.during U), v.Macro → ∀ d > 0,
    (p.lease z W).Paid hc v d p.u
  sensor : ∃ x, (p.session z W).strong U x ∧ (q.session z W).strong U x ∧
    (p.session z W).small U x η ∧
    (p.lease z W).job.Captures (p.run.during U) p.u (p.run.lifted x) η

def Yellow : Prop :=
  ∀ η > 0, ∃ W, Pilot U z A p q η W

structure Daisy : Prop where
  triumph : ∃ hc : (p.run.cap p.limit z A).Valid (p.run.during U),
    (p.lease z A).Triumph hc p.u
  leads : p.Leads U z A q

end Notary.Claim
end OAI.NumberTheory.Langlands.LatticeModifications
