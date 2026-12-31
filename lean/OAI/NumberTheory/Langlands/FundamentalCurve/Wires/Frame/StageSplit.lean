module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Split
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.State

/-!
# Kernel split interface over a stage
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped Ac Classical
open Shadow

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}
  {P : Pool W.Live} {d : Model k P}

namespace Wires.Frame

open scoped Cardinal

variable {M : Type} {m : M → Model k P}

def StateSplittable (B : Stage m) (a : M) (F : W.Frame (m a))
    (s : Scores A (m a).R) : Prop :=
  ∀ (S : B.State) (b : S.R) (D : Set P.I), #D < P.κ →
    (∃ t : Finset P.I, Disjoint ↑t D ∧ S.values b a ∈ (m a).onWord t) →
    0 < s.rank (S.values b a) → s.rank (S.values b a) < 1 →
    ∃ (T U : B.State) (f : S.R →ₐ[k] T.R) (g : S.R →ₐ[k] U.R),
      F.Splits (fun x => S.values x a) b
        (fun x => T.values (f x) a) (fun x => U.values (g x) a) ∧
      ∃ J : Set P.I, J.Countable ∧ Disjoint J D ∧
        ∀ (t : Finset P.I), Disjoint ↑t J → ∀ x, x ∈ S.word t →
          T.values (f x) = S.values x ∧ U.values (g x) = S.values x

/-- Joint variant: split a second ring R whose image commutes with S, carrying
S along preserving commutations and shared elements. -/
def StateSplittable' (B : Stage m) (a : M) (F : W.Frame (m a))
    (s : Scores A (m a).R) : Prop :=
  ∀ (S : B.State) {R : Type} [CommRing R] [Algebra k R] (ρ : R →ₐ[k] (m a).R)
    (b : R) (D : Set P.I),
    (∀ x y, Commute (ρ x) (S.values y a)) →
    #D < P.κ →
    (∃ t : Finset P.I, Disjoint ↑t D ∧ ρ b ∈ (m a).onWord t) →
    s.rat (ρ b) → 0 < s.rank (ρ b) → s.rank (ρ b) < 1 →
    ∃ (T U : B.State) (f : S.R →ₐ[k] T.R) (g : S.R →ₐ[k] U.R)
      (σ τ : R →ₐ[k] (m a).R),
      F.Splits ρ b σ τ ∧
      (∀ x y, Commute (σ x) (T.values (f y) a)) ∧
      (∀ x y, Commute (τ x) (U.values (g y) a)) ∧
      (∀ x y, ρ x = S.values y a →
        σ x = T.values (f y) a ∧ τ x = U.values (g y) a) ∧
      ∃ J : Set P.I, J.Countable ∧ Disjoint J D ∧
        (∀ (t : Finset P.I), Disjoint ↑t J → ∀ x, x ∈ S.word t →
          T.values (f x) = S.values x ∧ U.values (g x) = S.values x) ∧
        (∀ (t : Finset P.I), Disjoint ↑t J → ∀ x, ρ x ∈ (m a).onWord t →
          σ x = ρ x ∧ τ x = ρ x)
