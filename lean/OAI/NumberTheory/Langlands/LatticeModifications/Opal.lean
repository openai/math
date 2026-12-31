module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hum
public import OAI.NumberTheory.Langlands.LatticeModifications.OrthoTint
public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.LocalPay
public import OAI.NumberTheory.Langlands.LatticeModifications.Tariff

/-!
# Pricing a drum chart by adding notes

At station scale, assume the family of joint capsule sales D(s,z,h)
can be obtained using job sites arbitrarily (even pointwise) close
to the indicated precise depths at the drum slot. Then for any one
depth axis in that slot we can compare pressure gaps from any finite
tests in D with those in the system with an added worker-copy; we
may deduct price proportional to that axis. This includes joins
mixing any scores (also tiers from the same ray).

P4 axial probes for box pressure.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands
open Filter Crystal _root_.Topology
universe u

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u}
variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} [Serre.Available.{u}]

namespace Drum

variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)] {U : UFrame I}

/-- A pay guarantee for the drum. -/
structure Paycheck (r : Station I l y) (D : ∀ i, Vox R p (C i)) (q : Gears) (P : Reserve)
    (A : Badges) (d : Drum S I)
    (v : Viewport U) {Z : Finset ℕ} (B : Stand r.v Z) (k : Z)
    (c : ∀ t : d.Tape A, ScoreChart (S.Pegboard Z) (Badge → ℝ)
      ((d.capsule r D q P A t).aerial.Pic v)) : Prop where
  free (n : d.Note A) (t) : LocalPay B.cone (c t) (c (n::t)) 0

  axial (n : d.Note A) (a : S.clock.Osc) (read : (B.atSlot k).reading a.1 = n.val)
      {z g} (zone : CardZone 10 B.cone z g)
      (b : S.clock.Osc → ℝ)
      (hb : ∀ j, Tendsto (fun i => (B.atSlot k).base j / v.width i) U.f (𝓝 (b j))) :
    ∃ cap > (0:ℝ), ∀ ℓ ∈ Set.Icc 0 cap, ∀ t,
      LocalPay (Metric.closedBall z g) (c t) (c (n::t)) (fun x => ℓ * (b a + x (k,a)))

end Drum

def Fleet.Opal (f : Fleet R p) (l : S.Scope p) : Prop :=
  ∀ {I : Type u} {U : UFrame I} [U.CI] {y : ℕ → S.QuakeShape}
    (r : Station I l y)
    {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
    [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
    (D : ∀ i, Vox R p (C i)), (∀ i, f.has (D i)) →
  ∀ (q : Gears) (P : Reserve) (A : Badges) (d : Drum S I),
    r.Valid U A → d.Valid r U A →
  ∀ (v : Viewport U) {Z : Finset ℕ} (B : Stand r.v Z), B.Good U r.v0.tariff →
  ∀ (hk : d.slot ∈ Z)
    (c : ∀ t : d.Tape A, ScoreChart (S.Pegboard Z) (Badge → ℝ)
      ((d.capsule r D q P A t).aerial.Pic v))

    (hc : ∀ t s, (d.dyed r D q P A t s).Valid U),
    (∀ t s z, z ∈ B.cone → ∀ radius : I → ℝ, (∀ i, 0 < radius i) →
      ∀ h, (d.dyed r D q P A t s).Sold (hc t s) v
        (B.arrived r A ⟨_,hk⟩ v.width z radius) h (c t s z h)) →
    d.Paycheck r D q P A v B ⟨_,hk⟩ c

end OAI.NumberTheory.Langlands.LatticeModifications
