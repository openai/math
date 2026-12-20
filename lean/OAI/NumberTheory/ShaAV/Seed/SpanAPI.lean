module

public import OAI.NumberTheory.ShaAV.Seed.Sec
public import OAI.NumberTheory.ShaAV.Twist.AV
public import OAI.NumberTheory.ShaAV.Poincare.Simple
public import OAI.NumberTheory.ShaAV.NN.Basic

@[expose] public section

namespace SAV.Span

open OAI.NumberTheory.RankCircuits Real OAI.NumberTheory.ShaFiniteness

/-- Divisibility bound on the two tubes (or just one if τ=0). -/
def TubeBound {X : AV} {F : Amb} {hF : X.Defined F}
    (T : Twist (X.auto hF)) (u τ : X) (p : Nat.Primes) (j d : ℕ) (f : X → ℂ) : Prop :=
  ∀ e : Pad p, ∀ t : X, (t = 0 ∨ t = τ) →
    ∀ x, X.chord (.fin e) x (T.ctr e - u + t) ≤ (p.val : ℝ)⁻¹ →
      X.fee 1 d (.fin e) f x ≤ (p.val : ℝ)⁻¹ ^ j

class PlainAPI : Prop where
  /-- The plain supply of small sections, no tube constraints. -/
  plain (X : AV) [X.Standard] [X.Algebraic] :
    ∃ C : ℝ, 0 < C ∧
    ∀ (K : Amb), X.Defined K → ∀ d : ℕ,
      Submodule.span ℂ {f | X.SmallSec 1 d X.act K (C * d) f} = X.sec 1 d

class API [NNData] : Prop extends PlainAPI where
  /-- Spanning the degree L section space at cost O(L), under the
  high-period and other hypotheses for the switch construction.
  The constants are independent of K and of the twist. -/
  for_switch (X : AV) [X.Standard] [X.Algebraic] [X.Simple] (hg : 0 < X.g)
      (F : Amb) [NumberField F] (hF : X.Defined F) :
    ∃ C : ℕ, 1 ≤ C ∧
    ∀ {K : Amb} [NumberField K] {u τ : X} {p : Nat.Primes} {m L D M : ℕ}
      (T : Twist (X.auto hF)),
      F ≤ K → T.Defined K u → X.Rat alg u → X.height u ≤ 1 →
      X.Rat K τ → 1 ≤ D → D • τ = 0 → adelicCost K ≤ L → C ≤ p.val →
      0 < m → C ≤ L → log p.val * ((m : ℝ) / L)^(X.g+1) ≤ 2 → log p.val ≤ L →
      1 ≤ M → T.Killed M → T.Hard (((L : ℝ)*D+2)^C) →
      Submodule.span ℂ {f | X.SmallSec 1 L X.act K ((C : ℝ) * L) f ∧
        TubeBound T u τ p (m * X.e) L f} = X.sec 1 L

end SAV.Span
