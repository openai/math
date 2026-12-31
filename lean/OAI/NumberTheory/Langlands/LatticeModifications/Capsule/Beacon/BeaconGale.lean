module

public import OAI.NumberTheory.Langlands.LatticeModifications.SweepBeacon
public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Gales

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Capsule
open Gale Filter
open scoped Ac

set_option autoImplicit false

universe u
variable [GenericKit.{0}] [Serre.Available.{u}]
  {I : Type u} {U : UFrame I}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {r : Station I l y} {A : Badges}
  {c : Capsule C (r.poses A)} {v : Viewport U}

lemma Beacon.forecast {hv : c.Valid U} {a H V} (h : c.Beacon v hv a H V) (hH : 0 < H)
    {allowed w} (g : r.Climate U A c allowed w)
    (N : ℕ) (ε : ℝ) (he : 0 < ε) (B : ℝ) :
    ∀ᶠ q in V.f, ∀ P ∈ Set.Icc 0 (B * (v.width q.1 * H)),
      Nonempty (Forecast (r.v q.1) A.slots (c.ray v H q) (allowed N q.1) w
        (v.width q.1 * H) P ε N) := by
  apply h.follows
  intro α ha
  filter_upwards [g N ε he B α ha, v.wide H] with i hi wide T P hp
  exact hi _ (mul_pos (v.width_pos _) hH) P hp _ wide T

end OAI.NumberTheory.Langlands.LatticeModifications.Capsule
