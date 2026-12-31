module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Season
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Waltz

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Wall.WT
open AG Filter Lamp Mint Ordnance

variable {R : Roster} {S : Shape R}
    [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
    [ReelBase R] [ReelLegend R]
    [Subsingleton R.I] [HomeAPI R]
    {σ τ ρ : Type} [Finite σ] [Finite τ] [Finite ρ]
    {a b : ℕ}
    {A : Ordnance S} {dA : Dial S σ}

variable [Crossing R.p R.k R.n R.E]
    {r : S.Rattle} {z : r.Hot}
    {B : Ordnance r.dst} {dB : Dial r.dst τ}
    {E : A.Edition ρ}
    {g : (σ → ℚ) →ₗ[ℚ] (ρ → ℚ)}
    {f : (τ → ℚ) →ₗ[ℚ] (ρ → ℚ)}

namespace Waltz
variable
    (q : Years r.dst a (B.usingLabels A.D).floor)
    (r' : Years S a (A.usingLabels A.D).floor)
    {Y} {Q : Post.{1} A ρ Unit Y} {p : Y.Roof (q.2.1.node z.i Unit)}
    {u : Y.Roof (r'.2.1.node z.i Unit)}
    (w : Waltz z A B dA dB E g f q.2.1 r'.2.1 Q p u)
    (h : Q.Hall E.chart)
    (al : (B.usingLabels A.D).WTReady) (ar : A.WTReady)
    (dl : dB.Valid) (dr : dA.Valid)


def season :
    Season B A dB dA z.i E (r.swingChord A B f) g a a where
  center := Y
  hall := Q
  coherent := h
  left :=
    { year := q
      shift := 0
      path := p
      door := w.left
      valid := fun y => daily_valid al dl y
      admitted := h.valid }
  right :=
    { year := r'
      shift := 0
      path := u
      door := w.right
      valid := fun y => daily_valid (A := A.usingLabels A.D) ar dr y
      admitted := h.valid }

theorem compares (e : (S.profile z.i).Aux → ℕ) (x) :
    (season q r' w h al ar dl dr).Compares .wall e e x (bounded.act z.swingCorr x) :=
  fun j => w.compare j e x

end Waltz
end Wall.WT
end OAI.NumberTheory.Langlands.LatticeModifications
