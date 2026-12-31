module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Scene
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.WitnessPost

/-!
The energetic and asymptotic hypotheses in the moment comparison.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

open Entangle Filter Topology
open scoped ENNReal Matrix.Norms.Elementwise

variable {I : Type} (U : UFrame I) (s : I → ℝ)

/-- Square-tail hypothesis in the form used by the application:
availability of a grade with vanishing centered energy and
bounded fourth moment of cell means. -/
def Light (P : I → Plate) (T : Test₂) : Prop :=
  ∃ n : I → ℕ, ∃ F : ∀ i, FlagChain (P i).obj (n i),
    ∃ h : ∀ i, (P i).c.Good (F i),
      Tendsto (fun i => s i * (((P i).c.centerGrade (F i) (h i).reg).w T).toReal) U.f (𝓝 0) ∧
      ∃ C, ∀ᶠ i in U.f, s i * ∑ j, (F i).mass j * ((P i).c.θ (F i) j T)^4 ≤ C

/-- Pointwise lower bounded Euler costs after scaling. -/
def Floor (e : I → Form Test₂) : Prop :=
  ∀ P ∈ tests (Fin 2), ∀ Q ∈ tests (Fin 2), ∃ b, ∀ᶠ i in U.f, b ≤ s i * e i P Q

/-- Pre-stage energy requirements.
`r`: rank of X in the limit
`cost`: limit Euler cost at x+dummy vs y
-/
structure Budget (S : I → Scene) (κ : Fin 2 → ℝ) (σ : Bool) (r cost : ℝ) : Prop where
  pos : ∀ i, 0 < s i
  rank : Tendsto (fun i => s i * rk (⊤ : (S i).X.obj)) U.f (𝓝 r)
  valid : ∀ i, (S i).Valid
  ambient : ∃ e, (∀ i, AX (S i).L.c κ (e i)) ∧ Floor U s e
  core : ∃ e, (∀ i, AX (S i).X.c κ (e i)) ∧ Floor U s e ∧
    Tendsto (fun i => s i * e i (x σ + dummy) (y σ)) U.f (𝓝 cost)
  total (T) : Tendsto (fun i => s i * (S i).X.c.d T ⊤) U.f (𝓝 0)
  light : Light U s (fun i => (S i).X) (A σ)
  finite : ∀ i, (S i).chart.w (A σ) ≠ ∞
  bound : ∃ C, ∀ᶠ i in U.f, s i * ((S i).chart.w (A σ)).toReal ≤ C

abbrev Background (S : I → Scene) (post : Plate) :=
  RankLimit U (fun i => (S i).graded) s post.obj

variable {U s} {S : I → Scene} {post : Plate}

/-- Where a Z cut ultimately arrives: grade, then take the rank limit. -/
def arrive (q : Background U s S post) (u : ∀ i, (S i).Z.obj) : post.obj :=
  q (fun i => (S i).gr (u i))

abbrev Witness (q : Background U s S post) : Prop :=
  WitnessPost q (fun i => (S i).chart) post.c

end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
