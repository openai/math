module

public import OAI.NumberTheory.Langlands.LatticeModifications.Daylight.Circle

/-!
# Aperture parameters allowing arbitrary chips

Splice in actual widths (instead of the legacy rational widths).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Daylight

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} (D : Daylight S) {a : S.QuakeShape}

def apertureX (z : l.RootDay a) (s : Set S.clock.Color) (R : ℝ)
    (x : Badge → Chip) (A : Badges) : ℝ :=
  D.rate l z s * R * ∑ b ∈ A, (x b).width

lemma apertureX_pos (z : l.RootDay a) (s : Set S.clock.Color)
    {R} (hR : 0 < R) (x : Badge → Chip) {A : Badges} (hA : A.Nonempty) :
    0 < D.apertureX z s R x A :=
  mul_pos (mul_pos (D.pos ..) hR) (Finset.sum_pos (fun b _ => (x b).width_pos) hA)

variable {I : Type*} {y : ℕ → S.QuakeShape} {j : ℕ} {v : I → Venue l y}

def LetsX (U : UFrame I) (s : Schedule S.clock) (x : Badge → Chip) (A : Badges)
    (f : Fleck v j) (u : ℝ) : Prop :=
  ∃ z K R, f.FirstLight U z ∧ Compact p (y j) K ∧ (∀ b ∈ A, s.color b.col ∈ K) ∧
    0 < R ∧ (∀ i, R ≤ f.blot.w i) ∧ u ≤ D.apertureX z K R x A

end OAI.NumberTheory.Langlands.LatticeModifications.Daylight
