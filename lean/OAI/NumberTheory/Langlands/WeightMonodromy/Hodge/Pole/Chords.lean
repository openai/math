module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Mix
public import OAI.ArithmeticGeometry.Langlands.Sen.CC.CCDynamics

/-!
# Padé constraints on period jets

We work with a matrix defect R on a single jet of length J. An identity
through order N holds to length J at coefficient N, length J-1 at coefficient
N-1, and so on. Once transported to the annulus with an extra t^(N-J), this
will permit a substitution by a variable with a simple pole.

* W (weighted): for dynamics not semisimple-integral, we can arrange both
  zero defect (the anchor) and nonzero defect with a proportional saving in
  degree, even at arbitrary target order n.
* E (rational effectivity): if semisimple-integral but the minimum is negative,
  exploit the special shape of the spectra. Now q can be fixed; we use a common
  defect for many target orders n. Here the anchor can in addition be pushed
  to arbitrarily high orders.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole

open ArithmeticGeometry.Langlands.Sen.CC

variable [PeriodRings] {p : ℕ} [Fact p.Prime] {d : Type} [Fintype d] [DecidableEq d]
  (D : Dynamics p d)

def Chord (J N n : ℕ) (q : ℕ → ℚ_[p]) (R : Matrix d d (Jet D.K J)) : Prop :=
  ∀ k ≤ N,
    Jet.t D.K J ^ (N-k) •
      (mix q (D.coeff J) k - R * mix (spike n : ℕ → ℚ_[p]) (D.coeff J) k) = 0

structure Chords : Prop where
  w (hf : ¬ D.Semisimple) :
    ∃ M C : ℕ, 0 < C ∧ ∀ J N n : ℕ, ∀ h : M ≤ J,
      0 < N → C*J ≤ N →
      ∃ qa qb R,
        Low qa (N-J) ∧ Low qb (N-J) ∧
        Chord D J N n qa 0 ∧ Chord D J N n qb R ∧
        R.map (Jet.res D.K h) ≠ 0
  e (hs : D.Semisimple) (hf : ¬ D.Nonneg) :
    ∃ l M : ℕ, 0 < l ∧ l ≤ M ∧
      ∃ qa qb, ∃ (R : Matrix d d (Jet D.K 1)),
        Low qa l ∧ Low qb (l-1) ∧ R.map (Jet.res D.K le_rfl) ≠ 0 ∧
        ∀ n ≥ M, Even n →
          Chord D 1 n n qb R ∧
          ∀ N > n, Chord D (N-n) N n qa 0

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole
