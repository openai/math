module

public import OAI.NumberTheory.Transcendence.Modularity.Base
public import OAI.NumberTheory.Transcendence.Modularity.Volume.Coeff

/-!
# Volume: height contribution

For each fixed level `N`, let the box contain all entries (newforms with
nonnegative Tate twist) through shape bound `D`. This node asserts:

* number of entries `O((D+1)^3)`;
* **low-index evaluation minor**: for any subset of these entries, a
  square determinant of Fourier eigenvalues on indices coprime to level,
  with controlled valuation.

Only needed along a power sequence in `D`, as part of a qualitative
modularity proof. The determinant bound comes from a larger, nonzero
determinant on the full box, whose square is an integer by Galois stability.
Its archimedean height is controlled using a mixed-weight Sturm bound
(`Classicality.Detection`) and Petersson boundedness.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

def Entry.box (D N : ℕ) : Set Entry :=
  {e | e.m ≤ D ∧ e.i ≤ D ∧ e.f.level ∣ N}

namespace Volume

class Height : Prop where
  count (N : ℕ) [NeZero N] :
    ∃ C : ℕ, ∀ D : ℕ, (Entry.box D N).Finite ∧ (Entry.box D N).ncard ≤ C * (D+1)^3
  det (p : Nat.Primes) (N : ℕ) [NeZero N] :
    ∃ C : ℕ, ∀ x D : ℕ, 0 < x → D = x ^ 10000 →
      ∀ {I : Type} [Fintype I] [DecidableEq I] (e : I → Entry), Function.Injective e →
        (∀ i, e i ∈ Entry.box D N) →
        ∃ n : I → ℕ, (∀ i, 0 < n i ∧ (n i).Coprime N) ∧
          1 ≤ ‖(Matrix.of (fun i j => (ιp p).symm ((e i).a (n j)))).det‖ *
            (p.val : ℝ)^(C * D^3 * D * x)

end Volume
end OAI.NumberTheory.Transcendence.Modularity
