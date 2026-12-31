module

public import OAI.NumberTheory.Langlands.Degree.EnergyAPI
public import OAI.NumberTheory.Langlands.DegreeTensorDefs

/-!
# Local residuals

A cell [x,y] evaluated against strike t; rank r, bias b (total residual)
and raw mean-square error e in rank units.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open scoped NNReal
set_option autoImplicit false

variable {L : Type} [CompleteLattice L] [Ranked L]

structure RMS (D : Degree L) (t r b e : ℝ) : Prop where
  finite : D.hn.L2
  mass : rk (⊤ : L) = r
  bias : D.total - t * r = b
  error : D.energy.toReal - 2 * t * D.total + t^2 * r = e

def Sway [CutOK L] (D : Degree L) (x y : L) (t r b e : ℝ) :=
  ∃ (h : x ≤ y) (hx : D x ≠ ⊥) (hy : D y ≠ ⊥), RMS (D.slice h hx hy) t r b e

variable [CutOK L] {D : Degree L} {x y : L} {t r b e : ℝ}

lemma Sway.mass (h : Sway D x y t r b e) : rk y - rk x = r :=
  let ⟨_,_,_,m⟩ := h
  m.mass

lemma Sway.bias (h : Sway D x y t r b e) :
    (D y).toReal - (D x).toReal - t * r = b := by
  obtain ⟨_,_,_,m⟩ := h
  simpa [Degree.total_slice] using m.bias


class SwayLaw : Prop where
  tensor {L M N : Type}
    [CompleteLattice L] [Ranked L] [CutOK L]
    [CompleteLattice M] [Ranked M] [CutOK M]
    [CompleteLattice N] [Ranked N] [CutOK N]
    {P : IndepPair L M N} {D : Degree L} {E : Degree M} {H : Degree N}
    {x y : L} {u v : M} {t r b e s r' b' e' : ℝ}
    (hp : P.Reverse D E H)
    (h : Sway D x y t r b e) (k : Sway E u v s r' b' e') :
    Sway H (P.rect y u ⊔ P.left x) (P.rect y v ⊔ P.left x)
      (t+s) (r*r') (b*r' + r*b') (e*r' + r*e' + 2*b*b')

lemma Sway.rank_nonneg (h : Sway D x y t r b e) : 0 ≤ r := by
  obtain ⟨_,_,_,m⟩ := h
  rw [← m.mass]
  exact rk_nonneg _

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
