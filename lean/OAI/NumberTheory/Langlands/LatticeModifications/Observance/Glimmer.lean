module

public import OAI.NumberTheory.Langlands.LatticeModifications.Observance.Glow
public import OAI.NumberTheory.Langlands.LatticeModifications.Moray.Clear

/-!
# Vertical calculation for the epoch timing test

Provider of `Tide` (input to `Relay`) at positive yaw, for a finite family of
disjoint plaques under a common reference geometry as in the Trace assembly.
Also provides credentials: the displacements used in the timing test really
are envelopes on the relevant price prescriptions; these and other fields
are intended to help in reading them using station offers; the arithmetic
interpretation itself is outside this file.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Observance

open Filter Supply KH Filigree Inspector Moray Wall

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [Serre.Available.{0}] [VelocityKit.{0}]
  {B : Backdrop} {o : Outpost B} {l : S.Scope o.p}
  {I ι : Type} {U : UFrame I} {y : ℕ → S.QuakeShape}

/-- Data that lets one interpret the displacement *inputs* of
`Reflects` on this epoch (apart from activation by ambient law packages).
Crucially we require `Forms`, not just a property of an `env` with no proof
of validity. -/
structure Credential (G : Legend.Patch l) (j : ℕ) (b : ℚ)
    (P : ι → Province l) (u : ∀ s, Gallery (P s)) (x : Dose o l) : Prop where
  ci : x.U.CI
  land : (Terrain.land x.T x.t x.z).Valid x.U x.A
  valid : x.cap.Valid x.U
  slots : x.A.slots = {j}
  openAt s : G.OpenAt ((P s).legend x.y j) x.t.venue
  fee s n : (P s).O.Valid ((b : ℝ) • (u s).fee n)
  forms (H : x.cap.Valid x.U) (r : Viewport x.U) :
    (∀ i, r.width i = 1) → ∀ s n,
      let a := (b : ℝ) • (u s).fee n
      (x.cap.book H r).book.surface.Forms (KH.displacement (P s) j H r a)
        ((Terrain.land x.T x.t x.z).Home x.U x.A)
        (fun y => limUnder y.f (fun e => a ((P s).loc j e.2)))

variable (o)

/-- Credential provision at the outer-frame word. -/
def Flash (G : Legend.Patch l)
    (d : Deck U) (t : Terrain l y) (f : Face) (j : ℕ)
    (b : ℚ) (w : I → Sigils) (P : ι → Province l) (u : ∀ s, Gallery (P s)) : Prop :=
  ∀ᶠ i in U.f, ∀ A z, Filigree.Ticket (d.epoch.inn i) f 1 0 w A z →
    Credential G j b P u (stayDose (o := o) d t i A z)

variable (l)

/-- Solver: verify the Relay input and provide displacement credentials
simultaneously. -/
structure Glimmer (D : Daylight S) (r : Reservoir) (c : Census) : Prop where
  tide : Moray.Fuel D r c o l →
    ∀ {I ι : Type} [Fintype ι] {U : UFrame I} {d : Deck U} {y} {t : Terrain l y}
      {g : Rise l Unit} {f j b w} {P : ι → Province l} {u : ∀ s, Gallery (P s)}
      {bare : Pantry g} {M : ι → Pantry g} {v : ι → S.FanMap} {K q},
      bare.Gate r K t f j →
      (∀ s, (M s).Valid r) →
      (Pairwise fun s s' => Disjoint ((v s).coin l) ((v s').coin l)) →
      (∀ s z, 0 < z → (M s).L.toll (v s) z ≤ bare.L.toll (v s) z) →
      (∀ s, ((M s).district D (v s)).Shows (c.emblem l) (u s)) →
      0 < b → OpenYear d f 1 0 w →
      0 < q → q ≤ 4 * bare.rate D K → (∀ s, q ≤ 4 * (M s).rate D K) →
      (∀ᶠ i in U.f, ∀ A z, Filigree.Ticket (d.epoch.inn i) f 1 0 w A z →
        let x := stayDose (o := o) d t i A z
        XP.Live f q A.width b ∧ x.cap.Valid x.U) →
      Tide o D (c.emblem l) d t f j b w (fun s => (M s).district D (v s)) P u ∧
        Flash o (c.emblem l) d t f j b w P u

end OAI.NumberTheory.Langlands.LatticeModifications.Observance
