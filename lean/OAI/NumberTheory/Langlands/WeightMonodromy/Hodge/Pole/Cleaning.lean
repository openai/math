module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Extraction

/-!
# Cleaning the digits on a fixed band

Before paying and moving out from the unit circle: approximate
by Laurent-Witt vectors of the unit ball. Here we only retain
approximation at the matched edges and a uniform bound.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole

open ArithmeticGeometry.Langlands.FF ArithmeticGeometry.Langlands.Sen.CC Filter

variable {p : ℕ} [Fact p.Prime]

variable (p) in
abbrev LInt := Witt.Laurent p (unitBall (Flat p))

def Digits {S : Set (Cp p)} (T : Tower (Cp p) S) (z : T.X → LInt p) : Prop :=
  ∀ i, T.TiltFn (fun x => ((z x).digit i).val)

variable [Theory] [WittData]

abbrev liftInt : LInt p →ₐ[ℚ_[p]] Plus p := B.ofLaurent ..

variable (p) in
def Cleaning : Prop :=
  ∀ {b : Band p} {w : Grade} {N : ℕ} {f : Gp p → Plus p}, Sail b w N f →
    ∀ K J : ℕ, 2 ≤ J →
      ∃ c : ℝ, ∀ᶠ s in large K, ∀ R : Scene p s J,
        ∃ z, Digits R.drift.T z ∧
          (∀ x, G 1 (liftInt (z x)) c) ∧
          ∀ x g, R.Good x g →
            G 1 (liftInt (z x) - f g) ((N+1)*(J-1)*s.m + c)

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole
