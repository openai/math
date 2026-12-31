module

public import OAI.NumberTheory.Langlands.LatticeModifications.Spot
public import OAI.NumberTheory.Langlands.LatticeModifications.PointLease
public import OAI.NumberTheory.Langlands.LatticeModifications.Tier

/-!
# Point job at a station

Geometry and rent at a displacement. Used on single-slot words. Reference
zero expected for the quoted rent.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Station

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {I : Type} {y : ℕ → S.QuakeShape}
  (r : Station I l y) (A : Badges) {j : ℕ} (f : Fleck r.v j)

def spot (i : I) (t : ℝ) : Set (r.poses A i) :=
  {P | f.Zone i t P ∧ P.Inside r.x (r.micro i) A}

lemma spot_down (i) {u t}
    (n : S.clock.Native p ((y j).order false) f.blot.w) (h : u ≤ t) :
    r.spot A f i t ⊆ r.spot A f i u :=
  fun _ hP => ⟨hP.1.down n h, hP.2⟩

variable [GenericKit.{0}] {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]

def lease (c : Capsule C (r.poses A)) : Lease c where
  area := r.spot A f
  r a := r.s0.sigma A * f.blot.rent a

end OAI.NumberTheory.Langlands.LatticeModifications.Station
