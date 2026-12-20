module

public import OAI.NumberTheory.RankCircuits.Analytic.Alphabet
public import OAI.NumberTheory.RankCircuits.DeskTheory.API
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NumberField Real DeskTheory

namespace Band

variable (b : Band) (K : Type) [Field K] [NumberField K]

/-- Archimedean edge correction. -/
def edge :=
  (b.a⁻¹ * log b.a⁻¹ - b.b⁻¹ * log b.b⁻¹ - b.mu * log b.mu)/2

/-- Leading sensor fee at log RMS w. -/
def feeG (w : ℝ) :=
  b.mu * (w + (1 - eulerMascheroniConstant)/2) + b.edge

/-- Target excess for a band. -/
def target :=
  b.mu * ((rdLog K - log (2*π) - eulerMascheroniConstant)/2 + wt K * b.ell) + b.edge

lemma feeG_eq (w : ℝ) :
    b.feeG w = b.target K + wt K * b.mu * (HR.vol K w - b.ell) := by
  unfold feeG target HR.vol HR.gaussianVol wt
  have := deg_cast_pos K
  field_simp
  ring

end Band

namespace DeskTheory

namespace Coupon

/-- A single embedding and sensor. Given the cue, one can predict the
center accurately, with predictor size controlled by ticket depth.
Predictor zero is always allowed size-wise. -/
def Forecast {M U : Type} (b : Band) (w g : ℝ) (center : M → ℂ) (d : ℝ)
    (cue : M → U) : Prop :=
  ∃ c : U → ℂ, ∀ m,
    ‖center m - c (cue m)‖ ≤ exp (w-g) ∧
    ‖c (cue m)‖ ≤ exp (w + d*b.a - 3*g)

variable {K F : Type} [Field K] [Field F] {I L : Type}

/-- Desk symbols. -/
abbrev Symbols (s : I → Finset (L → 𝓞 K)) (M : Type) :=
  M × ∀ i, ↥(s i)

variable {s : I → Finset (L → 𝓞 K)} {M : Type}

/-- Noisy sensor reading. -/
def reading (z : I → L → M → 𝓞 K) (i : I) (l : L) (x : Symbols s M) : 𝓞 K :=
  z i l x.1 + (x.2 i).val l

def ticket (ι : K →+* F) (d : ℝ) {U : Arch K → Type}
    (q : ∀ σ, M → U σ) : Ticket F (Symbols s M) :=
  fun σ ↦ Flow.Test.exact d (fun x ↦ q (σ.comp ι) x.1)

variable [NumberField K] [NumberField F] {S : Scene} {P : Setup F S}
variable [Fintype I] [Fintype L]

/-- Desk conclusions. -/
structure DeskOK (ι : K →+* F) (b : I → Band) (w : I → ℝ) (g : I → Arch K → ℝ)
    (z : I → L → M → 𝓞 K) (x : Desk P (Symbols s M)) : Prop where
  tag (i l) : x.Tag (b i) (fun a ↦ RingOfIntegers.mapRingHom ι (reading z i l a))
  e : x.e = log (Nat.card M) +
    ∑ i, (log (s i).card - Fintype.card L * (b i).ell)
  liquid (d : ℝ) (hd : 0 < d) {U : Arch K → Type} (q : ∀ σ, M → U σ)
      (h : ∀ i l σ, Forecast (b i) (w i) (g i σ)
        (fun m ↦ σ (z i l m)) d (q σ)) :
    x.liquid (ticket ι d q) ≤
      wt K * d * (∑ σ, Config.rangeLog (q σ)) +
      Fintype.card L * ∑ i, ((b i).feeG (w i) +
        100 / (b i).a * (wt K * ∑ σ, exp (-g i σ)))

end Coupon

/-- Gaussian coupon interface. -/
class Gaussian {F : Type} [Field F] [NumberField F] {S : Scene} (P : Setup F S) : Prop where
  coupon {K : Type} [Field K] [NumberField K] (ι : K →+* F) :
    ∃ B : ℝ, 0 ≤ B ∧
    ∀ {I L : Type} [Fintype I] [Fintype L]
      (b : I → Band) (w : I → ℝ) (g : I → Arch K → ℝ),
      (∀ i, (b i).b ≤ 2 * (b i).a) →
      (∀ i σ, 10 ≤ g i σ) →
      (∀ i σ, g i (star σ) = g i σ) →
      (∀ i σ, HR.spanN (g i σ) ∣ Fintype.card L) →
      (∀ i σ, B + g i σ ≤ w i) →
      ∃ s : I → Finset (L → 𝓞 K),
        (∀ i, HR.Alphabet (w i) (g i) (s i)) ∧
        ∀ {M : Type} [Nonempty M] [Finite M] (z : I → L → M → 𝓞 K),
          ∃ x : Desk P (Coupon.Symbols s M), Coupon.DeskOK ι b w g z x

end DeskTheory

end OAI.NumberTheory.RankCircuits
