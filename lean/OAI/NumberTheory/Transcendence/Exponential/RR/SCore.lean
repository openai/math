module

public import OAI.NumberTheory.Transcendence.Exponential.RR.SArithmetic

/-!
# Remaining estimates

Two inputs for the conclusion of the analytic engine.

* Accuracy in the chosen branch, by a fixed chain.
* Sensitivity of regular responses to monodromy, via a low-rank analytic argument.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.RR.S

open Matrix MatrixApprox Filter
open Real (exp log)
open scoped Kronecker Matrix.Norms.Frobenius

def AccuracyCore : Prop :=
  ∀ (s : Scene) (γ : Curves.πpath s.x s.x),
    ∃ k : ℝ, 1 ≤ k ∧
    ∀ {P R : ℝ} {c : ℕ}, 1 ≤ P → 1 ≤ R^c →
    ∀ {V H : Type} [Fintype V] [DecidableEq V] [Fintype H],
    Charge V P → Charge H P →
    ∀ {K : Subfield qbar} {σ : qbar →+* ℂ} {i}, σ i = Complex.I → i ∈ K →
    ∀ (F : Port V H qbar), Light K P R c F → Prepared K P R c F.d →
    ∀ (e : Extension P s (F.map σ)),
    ∀ L : ℕ, P ≤ L →
    ∃ (m n : ℕ) (p : Program L m n qbar),
      p.Ready K (k * (L * R^c)) ∧
      ‖(p.run F).map σ - e.target γ ⊗ₖ 1‖ ≤ exp (-L)

def Responds (s : Scene) (k P : ℝ) : Prop :=
  ∀ {R : ℝ} {c : ℕ}, 1 ≤ R^c →
  ∀ {V H W U H₀ : Type} [Fintype V] [DecidableEq V] [Fintype H]
    [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U] [Fintype H₀],
    Charge V P → Charge (W × U) P → Charge H P → Charge H₀ P →
  ∀ {F : Port V H ℂ} {F₀ : Port U H₀ ℂ}, LightArch P R c F →
    LightArch P R c F₀ → F₀.d = F.d →
  ∀ {C : Coord (W × U) V ℂ}, C.Small (10*P) →
  ∀ (e : Extension P s F) (e₀ : Extension P s F₀) {τ : ℝ}, 0 ≤ τ →
    (∀ γ i, ∃ j, ∀ l, e₀.g γ i l = if l = j then 1 else 0) →
    (∀ γ, ((C.mat ⊗ₖ 1) * e.g γ * (C.inv ⊗ₖ 1) - amplify W (e₀.g γ)).rank ≤
      τ * s.weight γ * Fintype.card V) →
  ∀ {Y : ℝ} {m n : ℕ}, P ≤ Y → m ≤ Y → n ≤ Y → (P+n) * R^c ≤ Y →
    Near ((√P + τ*k*Y*(1+log Y)) * Fintype.card V) (-Y)
      ((wide C _).change (wide C _) (F.rsp m n)) (amplify W (F₀.rsp m n))

def ResponseCore : Prop :=
  ∀ s : Scene, ∀ᶠ k in atTop, ∀ᶠ P in atTop, Responds s k P

end OAI.NumberTheory.Transcendence.Exponential.RR.S
