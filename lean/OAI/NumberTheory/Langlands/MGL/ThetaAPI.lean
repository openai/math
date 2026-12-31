module

public import OAI.NumberTheory.Langlands.GlobalCharacter
public import OAI.NumberTheory.Langlands.Adele.Rapid
public import OAI.NumberTheory.Langlands.MGL.Theta
public import OAI.NumberTheory.Langlands.MGL.Decay
public import OAI.NumberTheory.Langlands.MGL.Split
public import OAI.NumberTheory.Langlands.RS.Integral

/-!
# Statements on growth for global Whittaker series

P6, height lemmas. See also `MirabolicAPI` and `ArchAPI`.
-/

@[expose] public section

noncomputable section

open Filter

namespace OAI.NumberTheory.Langlands.MGL

open GroupTheory.Langlands

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

/-- Summable majorant on compact sets. -/
def NCompactBound (f : MGL n (Adele F) → ℂ) : Prop :=
  ∀ S : Set (MGL n (Adele F)), IsCompact S →
    ∃ b : (MGL n F ⧸ unip n F) → ℝ, Summable b ∧ ∀ γ, ∀ g ∈ S, ‖f (rat (leftOut γ) * g)‖ ≤ b γ

/-- A seed for summation over N(F)\G(F), with strong estimates. -/
structure StrongThetaSeed (ψ : AddCharacter (Adele F)) (f : MGL n (Adele F) → ℂ) : Prop where
  whittaker : ψ.IsWhittaker f
  continuous : Continuous f
  compact : NCompactBound f
  decay (d : ℕ) : ∃ B : ℝ, ∀ s ≥ B, ∃ C, 0 < C ∧ ∀ g,
    qheight g ^ d * nSeriesAbs f g * detNorm g ^ s ≤ C

variable (F)

/-- Interface theorem: global growth estimates. -/
class HaveTheta : Prop where
  decay_of_local {n : ℕ} (w : ∀ v : Place F, MGL n v.Comp → ℂ)
    (hw : ∀ᶠ v : Place F in cofinite, ∀ k ∈ maxK n v.Comp, w v k = 1)
    (hw' : ∀ v, LocalDecay (w v))
    (hw'' : ∃ d, ∀ᶠ v in cofinite, ∀ J, LocalDecayEstimate (w v) d J 1) (c : ℂ) :
    GlobalDecay (fun g => c * ∏ᶠ v, w v (eval v g))
  tilde {n : ℕ} {ψ : AddCharacter (Adele F)} {W : MGL n (Adele F) → ℂ}
    (hW : IsGoodWhittaker ψ W) : IsGoodWhittaker ψ⁻¹ (RS.tilde W)
  equal {n : ℕ} (hn : 0 < n) {ψ : AddCharacter (Adele F)} {W : MGL n (Adele F) → ℂ}
    (hW : IsGoodWhittaker ψ W) {Φ : (Fin n → Adele F) → ℂ} (hc : Continuous Φ)
    (hΦ : Adele.Rapid Φ) :
    StrongThetaSeed ψ (fun g => W g * Φ (lastRow g))
  adj {m : ℕ} (hm : 0 < m) {ψ : AddCharacter (Adele F)} {W : MGL (m+1) (Adele F) → ℂ}
    (hW : IsGoodWhittaker ψ W) :
    StrongThetaSeed ψ (fun g => W (embedUL (Nat.le_succ m) g))

  equal_compact {n : ℕ} (hn : 0 < n) {ψ : AddCharacter (Adele F)} {W : MGL n (Adele F) → ℂ}
    (hW : IsGoodWhittaker ψ W) {Φ : (Fin n → Adele F) → ℂ} (hΦ : Adele.Rapid Φ) :
    NCompactBound (fun g => W g * Φ (lastRow g))
  theta_decay {n : ℕ} (hn : 0 < n) {ψ : AddCharacter (Adele F)} {W : MGL n (Adele F) → ℂ}
    (hW : IsGoodWhittaker ψ W) (d : ℕ) :
    ∃ B : ℝ, ∀ s ≥ B, ∀ Φ, Adele.Rapid Φ → ∃ C, 0 < C ∧ ∀ g,
      qheight g ^ d * thetaAbs W Φ g * detNorm g ^ s ≤ C

end OAI.NumberTheory.Langlands.MGL
