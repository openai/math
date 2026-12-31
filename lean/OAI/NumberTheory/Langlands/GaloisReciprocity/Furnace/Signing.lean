module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.Experiment

/-!
# Centering notation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace

variable {ι : Type} [Fintype ι] {Ω : ι → Type}
variable {p : FinLaw (∀ i, Ω i)} {δ : ℝ}

variable {S : Static} {W : Screen S} {A B : Alphabet}

def sign (N : ℝ) (Z : W.Flag B) : W.Flag B :=
  Z.scale (2*N) + Score2.constant (-N)

/-- Background centering calculus. -/
structure Signing : Prop where
  lip : LipLaw
  mean_lip {S : Static} {W : Screen S} (hr : W.rank = 1) {A : Alphabet}
      (U V : W.Flag A) : |U.mean - V.mean| ≤ dist U V
  run {S : Static} {W : Screen S} {A B : Alphabet} (f : Port A B)
      {N : ℝ} (hn : 0 < N) (Z : W.Flag A) :
    W.run f (sign N Z) = sign N (W.run f Z)
  mean_run {S : Static} {W : Screen S} {A B : Alphabet} (f : Port A B)
      (Z : W.Flag A) : (W.run f Z).mean = Z.mean
  flag {S : Static} {W W' : Screen S} (b : Beam W W') {N : ℝ}
      (hn : 0 < N) {A : Alphabet} (Z : W.Flag A) :
    b.flag (sign N Z) = sign N (b.flag Z)
  pair {S : Static} {W : Screen S} {A : Alphabet} {M N : ℝ}
      (hm : 0 < M) (hn : 0 < N) (U Z : W.Flag A) :
    (sign M U).pair (sign N Z) / (4*M*N) =
      U.pair Z - U.mean/2 - Z.mean/2 + W.rank/4
  pay {S : Static} {W : Screen S} {A : Alphabet}
      (fee : Fee W) {N : ℝ} (hn : 0 < N) (Z : W.Flag A)
      (hz : Z.InRange 0 1) :
    fee.pay (sign N Z) = ↑(2*N : ℝ) * fee.pay Z + ↑(-N*fee.total : ℝ)
  range {S : Static} {W : Screen S} {A : Alphabet} {N : ℝ} (hn : 0 < N)
      (U : W.Flag A) :
    U.InRange (-N) N ↔ ∃ Z : W.Flag A, Z.InRange 0 1 ∧ U = sign N Z

/-- Comparison of signed objective to sampled normalized objective.
Plug in positive tests in signed form to specify arbitrary signed tests. -/
def Fair (p : FinLaw (∀ i, Ω i)) (δ M : ℝ)
    (t : Meter A W Ω) (Y : (∀ i, Ω i) → W.Flag A)
    (obj : ∀ {B}, Port A B → W.Flag B → ℝ) : Prop :=
  ∀ {B} (f : Port A B) (Z : W.Flag B), Z.InRange 0 1 →
  ∀ {N : ℝ}, 0 < N →
    |obj f (sign N Z) / (4*M*N) -
      (t.expect p f Z - p.expect (fun w => (Y w).mean)/2 - Z.mean/2 + 1/4)| ≤
      10 * δ^4

end OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace
