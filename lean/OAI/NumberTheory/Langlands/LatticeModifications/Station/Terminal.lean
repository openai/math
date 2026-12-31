module

public import OAI.NumberTheory.Langlands.LatticeModifications.Walk
public import OAI.NumberTheory.Langlands.LatticeModifications.Tariff
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxCourt
public import OAI.NumberTheory.Langlands.LatticeModifications.CapsuleBook

/-!
# Terminal contact

The raw predicate is through one physical height at a time; priced hulls
can then be compared using differences of nested demands.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open MGL Filter
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type*} {U : UFrame I}

namespace Station

open CategoryTheory.Langlands
open scoped Ac
variable (r : Station I l y)

def rush (f : Badge) (i : I) (u : ℝ) :=
  (u * (r.x f).speed (r.micro i f)) • r.walk f

variable [GenericKit.{0}]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]

/-- Terminal contact at duration `R`, under score drop `g`. -/
def Terminal (U : UFrame I) (A : Badges) (k : ℕ) (f : Badge) (g : ℝ)
    (c : Capsule C (r.poses A)) (cut : ∀ i, r.poses A i → Sb (gen (C i) (c.bundle i))) :=
  ∀ R h, 0 < R → 0 < h → h < R * g → ∀ n ε, 0 < ε →
    ∀ᶠ i in U.f, ∀ u W, 0 < u → u*h ≤ W →
      ∀ w (X : ((r.v i).quake k).Loupe w) z,
        (y k).Accepts w (r.s0.side f.col) → (y k).Clear w p (r.v0.tariff k) z →
        ∀ (hk : k ∈ A.slots) P Q, r.Court A n i P → r.Court A n i Q →
          P.label = Q.label → P.offset = Q.offset →
          P.pair ⟨_,hk⟩ ∈ X.shell (z + R • r.rush f i u) →
          Q.pair ⟨_,hk⟩ ∈ X.shell (z + R • r.rush f i u) →
          gap (genTail W (u*h) (c.cut i P)) (genTail W (u*h) (cut i Q)) ≤ ε * (u*c.mass i)

end Station
end OAI.NumberTheory.Langlands.LatticeModifications
