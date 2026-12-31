module

public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Flexible
public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Staves
public import OAI.NumberTheory.Langlands.LatticeModifications.Encore

/-!
# Duration comparison API

Playback (correctness of recipes) and equality at microscopic
limit, quantified to cover larger widths, any seats.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Duration

open ArithmeticIntersections Arith Filter

variable [HaveSys] {B : Base} {T : PlaceTower} {K : LabelKit} {R : RateAtlas K}
  [LengthComplete B.R.G] (f : Festival B T R) {p : Nat.Primes}

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type}
    (r : Station I l y) (A : Badges) (U : UFrame I)

abbrev arrays : Set (ArrayOf r A) :=
  rolls U (fun i => r.mass A i * (r.s i).weight A) (unit f r A)
    (fun n => {x | r.Allows A n x.1 x.2})

/-- Correctness of the recorded trajectories, on all routes. -/
def Playback : Prop :=
  ∀ n k : ℕ, ∀ᶠ i in U.f, ∀ X, r.Allows A n i X →
    ∀ (j : r.threads ⊤ A i), ∀ t : ℝ, 0 ≤ t →
      f.Plays k (r.x j.1) (r.route ⊤ A i X j) t

variable [GenericKit.{0}] [VelocityKit.{0}]
  [SlopeTensor B.R] [NeutralTensor B.R] [(B.prime p).Central]

abbrev cap (e : EncoreSeat (B.prime p)) :=
  r.capsule (fun _ => (e.perform f).D) (f.gears S.chassis) ⊤ A

/-- Comparison with recession program. -/
structure Bridge : Prop where
  playback : Playback f r A U
  compareFlexible (v : Viewport U) (hv : ∀ i, v.width i = 1)
      {d : I → Badge → ℝ} (hd : Flexible r A U v.W d)
      {a : ArrayOf r A} (ha : a ∈ arrays f r A U) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in U.f, ∀ (b : Menu r A) (w : ℝ), 0 < w → w ≤ v.W i →
      (∀ x ∈ a i, b ⟨i,x⟩ ≤ w) →
        ∀ (e : EncoreSeat (B.prime p)),
          |length f r A d b a i e.s.e - (cap f r A e).cost v b a i| ≤ ε*w
  valid : r.Valid U A

variable {r A U f}

theorem Bridge.compare (self : Bridge f r A U)
    (v : Viewport U) (hv : ∀ i, v.width i = 1)
    {d : I → Badge → ℝ} (hd : Long r A v.W d)
    {a : ArrayOf r A} (ha : a ∈ arrays f r A U) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in U.f, ∀ (b : Menu r A) (w : ℝ), 0 < w → w ≤ v.W i →
    (∀ x ∈ a i, b ⟨i,x⟩ ≤ w) →
      ∀ (e : EncoreSeat (B.prime p)),
        |length f r A d b a i e.s.e - (cap f r A e).cost v b a i| ≤ ε*w :=
  self.compareFlexible v hv (hd.flexible self.valid (.of_forall v.W_pos)) ha ε he

end OAI.NumberTheory.Langlands.LatticeModifications.Duration
