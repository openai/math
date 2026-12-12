module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ThetaMatrix

/-!
# Theta gate, supplement
-/

@[expose] public section
noncomputable section

open Set
open scoped Matrix MatrixGroups UpperHalfPlane BigOperators

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

/-- Singular-value and theta-log majorant, exceptional distances as *p-adic Schanuel* appendix. -/
def Level.toll (l : Level) (C : ℝ) (b : Frame) (f : l.F) (p : l.A) : ℝ :=
  C + 4 * |Real.log (gap ((2:ℝ) • l.coord b f) / 2)| + |Real.log (gap (frac p))|

/-- *Arithmetic estimates* theta gate, also backing *p-adic Schanuel* theta matrix discussion. -/
structure ThetaMatrixLaws : Prop where
  gate : ThetaGate

  /-- Singular values via unitary-diagonal-unitary, determined up to permutation -/
  unique {I : Type} [DecidableEq I] [Fintype I] {A : Mat I} {r s}
      (h : Receipt A r) (k : Receipt A s) :
    ∃ e : Equiv.Perm I, ∀ i, r i = s (e i)

  pointwise {K : Set ℍ} (hK : IsCompact K) :
    ∃ C, 0 ≤ C ∧ ∀ τ ∈ K, ∀ (l : Level) (b w f p),
      let v := l.coord b f
      let B := l.toll C b f p
      |Real.log ‖oddNorm τ v‖| ≤ B ∧
      |Real.log ‖oddNorm τ ((2:ℝ) • v)‖| ≤ B ∧
      (p ≠ 0 → |Real.log ‖oddNorm τ ((2:ℝ) • (w : l.Half).val p)‖| ≤ B) ∧
      ∀ r, Receipt (l.block w τ v p) r → ∀ j, |r j| ≤ B

  moments (C : ℝ) (hC : 0 ≤ C) (n : ℕ) :
    ∃ D, ∀ (l : Level) b (r : l.F → l.A → ℝ),
      (∀ f p, |r f p| ≤ l.toll C b f p) →
      (𝔼 f, 𝔼 p, |r f p| ^ n) ≤ D ∧
      (𝔼 f, 𝔼 p : {p : l.A // p ≠ 0}, |r f p.val| ^ n) ≤ D

  /-- Signed frequency labels, modulo integer shifts -/
  signed (l : Level) (p : l.A) (σ) :
    ∃ v, sign σ • frac p = frac (if σ then -p else p) + inc v
  phase (l : Level) (p σ t v) :
    l.frequency t (p,σ) = e (-bracket (inc t) (sign σ • frac p + inc v) : ℝ)
  dual (l : Level) (γ : SL(2,ℤ)) (p : l.A) :
    ∃ v, LPerm ℝ γ (frac p) = frac (LPerm _ γ p) + inc v
  wave (l : Level) (b b' γ) (T : l.Carry b b' γ) (f) :
    perm (T.d f) * l.wave =
    l.wave * Matrix.diagonal (l.frequency (T.t f)) *
      perm (Equiv.prodCongr (LPerm _ γ) (Equiv.refl _))
  perm {I : Type} [Fintype I] [DecidableEq I] (e : Equiv.Perm I) (i j) :
    ThetaGates.perm e i j = if i = e j then 1 else 0
  unitary (l : Level) (b b' w γ) (h : refract γ b = b') :
    l.input b b' w γ ∈ unitary (Mat l.GridCoordinate)

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
