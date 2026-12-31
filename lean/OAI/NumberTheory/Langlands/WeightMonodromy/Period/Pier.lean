module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Challenge.Reach
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Harbor
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Spread.GoodTrace
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.Tracks
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.API
public import OAI.NumberTheory.Langlands.LFieldVisible

/-!
# Widths and lines chosen for sparse period arithmetic

A plan at one tick, prior to any chamber.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open Real Sight Sparse Incidence

structure Pier (c : Challenge) (t : ℕ) where
  K₀ : GField
  K : GField
  le : K₀ ≤ K
  α : ClosureHom ℚ ℚ_[c.P.p]
  bad : Finset Nat.Primes
  anchor : Nat.Primes
  T : ℝ
  H : ℝ
  M : ℝ
  /-- Inverse broad window depth. -/
  denom : ℕ+
  /-- Contact budget. -/
  b : ℝ
  n : ℕ
  mesh (θ : Harbor c.P) : Meshed K.G (Fin n)
  B : Shares.{0}
  slot (θ : Harbor c.P) : B ≃ (mesh θ).Vert
  /-- Base lines before translation. -/
  base (g : AbsGal c.P.F) : Line K.G H B
  γ (g : AbsGal c.P.F) (m : B) : AbsGal c.P.F
  coarse (g : AbsGal c.P.F) : K₀.G
  low (g : AbsGal c.P.F) (a : Label le (coarse g)) : AbsGal c.P.F

namespace Pier

open ArithmeticGeometry.Langlands

variable {c : Challenge} {t : ℕ} (p : Pier c t)

def W₁ : PosReal :=
  ⟨(p.denom.val : ℝ)⁻¹, inv_pos.mpr (Nat.cast_pos.mpr p.denom.property)⟩

abbrev place := p.K.visible p.α

def label (θ : Harbor c.P) (m : p.B) : AbsGal c.P.F :=
  c.P.loc.galMap θ.h * p.γ θ.g m

def line (θ : Harbor c.P) : Line p.K.G p.H p.B :=
  (p.base θ.g).shift (θ.j * log c.P.Q) (p.K.localProj p.α (c.P.base.galMap θ.h))

structure Ok : Prop where
  T : (t : ℝ) ≤ p.T
  size : Size p.T p.H p.M
  lowOrder : Sparse.lowOrder p.K₀ ≤ p.T
  cost : log (NumberField.rootDiscr p.K) ≤ p.T
  bad_card : (p.bad.card : ℝ) ≤ p.T
  unram : ∀ q, q ∉ p.bad → (FinPlace.ratEquiv.symm q).Unram p.K
  anchor : logPrime p.anchor ≤ p.T
  bad_anchor : p.anchor ∈ p.bad
  large : 29 ≤ p.anchor.val
  unram_anchor : (FinPlace.ratEquiv.symm p.anchor).Unram p.K
  clear : ∃ n : ℕ, Nat.card p.K.G ≤ c.P.p ^ n ∧ 100 * (n + 2 : ℝ) ≤ (t:ℝ)^200
  near (g m s k) :
    Word.mk 1 ((c.P.sheet s).a (p.γ g m) k) = Word.mk 1 ((c.P.sheet s).a g k)
  low (g a s k) :
    Word.mk 1 ((c.P.sheet s).low (p.low g a) k) = Word.mk 1 ((c.P.sheet s).low g k)
  tracks (θ) : Tracks p.H (p.mesh θ) (p.line θ) (p.slot θ)
  sheet (θ) : ∃ f k, (p.mesh θ).Sheet p.place.phaseData f k
  contact (θ) : p.place.phaseData.ContactLE (p.mesh θ).S p.b
  budget : p.b ≤ p.T
  fits (θ : Harbor c.P) (h : θ.j ≤ c.J t) : Sparse.Fits p.T p.H p.M (p.mesh θ)
  strength (g m) :
    (100 * 2 ^ t : ℝ) * p.W₁.val ≤
      ((p.base g).mark m).order * exp (((p.base g).mark m).left)
  fee (θ : Harbor c.P) (w : PosReal)
      (hw : p.W₁.val ≤ w.val * (2 ^ (t ^ 30) * (c.P.Q : ℝ) ^ θ.j)) :
    100 * (p.mesh θ).highOrd p.H * p.b * exp (p.mesh θ).I.hi / w ≤ 1 / t
  reach (θ m g) (a : Label p.le (p.coarse g))
      (h : Link p.bad ∅ le_rfl (p.mesh θ) a (p.slot θ m)) :
    c.Reach t θ.j (p.low g a) (p.label θ m)

end Pier

def PierAPI : Prop :=
  ∀ c : Challenge, c.P.GoodTrace → ∀ᶠ t in Filter.atTop, ∃ p : Pier c t, p.Ok

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
