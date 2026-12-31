module

public import OAI.NumberTheory.Langlands.LatticeModifications.PostageX

/-!
# Passive fill for one station and word

See also Feathers (on all terrain words).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter
open scoped Ac

def Backdrop.surchargeX (B : Backdrop) (x : Badge → Chip) (A : Badges) (m : Badge → Micro) : ℝ :=
  ∏ b ∈ A, B.gears.cost (x b) (m b)

lemma Backdrop.surchargeX_pos (B : Backdrop) (x A m) : 0 < B.surchargeX x A m :=
  Finset.prod_pos fun _ _ => B.gears.cost_pos ..

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop}
  [GenericKit.{0}] [VelocityKit.{0}]
  {I : Type}

namespace Point.Beacon

open CategoryTheory.Langlands

def Plumage (o : Beacon B I) {l : S.Scope o.p} {y} (r : Station I l y)
    (U : UFrame I) (A : Badges) : Prop :=
  let c := o.capX r A
  ∀ (n : ℕ) {ε : ℝ}, 0 < ε → ε < 1 →
    ∃ K > (0 : ℝ), ∀ᶠ i in U.f,
      ∀ P : r.poses A i, P.Tier n →
        ∃ s : Finset (r.poses A i),
          let e := B.surchargeX r.x A (r.micro i)
          (∀ Q ∈ s, Q.pair = P.pair ∧ r.Allows A n i Q) ∧
          s.card * c.mass i ≤ K * e ∧
          ∀ H : ℝ, 0 < H →
            (1-ε)*e*H ≤ rk (s.sup fun Q => genRed H (c.cut i Q))

lemma mass_eq (o : Beacon B I) {l : S.Scope o.p} {y} (r : Station I l y)
    (i : I) (zero : (r.s i).score = 0) (A : Badges) :
    (o.capX r A).mass i = A.mass (r.micro i) := by
  simp [capX, Station.capsule, Schedule.weight, zero]

end Point.Beacon
end OAI.NumberTheory.Langlands.LatticeModifications
