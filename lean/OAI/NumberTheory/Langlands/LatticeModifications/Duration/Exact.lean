module

public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Profile
public import OAI.NumberTheory.Langlands.LatticeModifications.Encore

/-!
# Alternative prefix criterion: comparison with exact flat

After embedding evaluation into an Encore seat, get one representative
with exact profile through the given width, with prefix lengths computed
using the exact product Gaussian tail lot instead of quota.
It approximates actual prefixes throughout: in directed gaps (both ways)
the difference is negligible compared to nominal prefix length.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Duration

def ExactNear {X : Type*} [Lattice X] [Ranked X] [BT X]
    (o z : X) (W mass error : ℝ) : Prop :=
  ∃ x, Accurate o x W mass 0 ∧
    ∀ h, 0 < h → h ≤ W →
      gap (packet o x h) o = mass * h ∧
      gap (packet o x h) (packet o z h) ≤ error * h ∧
      gap (packet o z h) (packet o x h) ≤ error * h

open ArithmeticIntersections Arith Filter

variable [HaveSys] {B : Base} {T : PlaceTower} {K : LabelKit} {R : RateAtlas K}
  [LengthComplete B.R.G] (f : Festival B T R) {p : Nat.Primes}
  [GenericKit.{0}] [SlopeTensor B.R]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type}
  (r : Station I l y) (A : Badges) (q : Filter I)
  (W : I → ℝ) (d : I → Badge → ℝ)

def ExactSeats [(B.prime p).Central] : Prop :=
  ∀ (n : ℕ) (ε : ℝ), 0 < ε →
    ∀ᶠ i in q, ∀ X, r.Allows A n i X →
      let z := rectangle f r A d i X
      let L := r.lot ⊤ A i
      let Q := r.quota ⊤ A i
      |L - Q| ≤ ε * Q ∧
        ∀ e : EncoreSeat (B.prime p),
          ExactNear 0 (e.s.emb ((B.prime p).sections.rep z e.s.e)) (W i) L (ε * Q)

def ExactProfiles : Prop :=
  (∃ cen : (B.prime p).Central, letI := cen; Nonempty (Encore (B.prime p))) ∧
  ∀ cen : (B.prime p).Central, letI := cen
    Encore (B.prime p) → ExactSeats f r A q W d

end OAI.NumberTheory.Langlands.LatticeModifications.Duration
