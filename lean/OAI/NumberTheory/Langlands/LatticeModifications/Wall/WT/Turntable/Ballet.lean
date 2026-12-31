module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Season
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Turntable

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

variable
    {r : S.Rotor} {B : Ordnance r.dst} {dB : Dial r.dst τ}
    {f : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)} {i : R.I}

namespace Turntable

variable
    (q : Years r.dst a (B.usingLabels A.D).floor)
    (r' : Years S b (A.usingLabels A.D).floor)
    {p : (r'.2.1.node i Unit).Roof (q.2.1.node i Unit)}
    {u v : List (Step R.n R.E)} (g : (r.wheel i).Ahead u v)
    (le : v.length + a ≤ b)
    (l : Post.Door B (daily (B.usingLabels A.D) dB i q) (daily A dA i r')
      (r.rollChord A B f) (-(v.map Step.charge).sum) p)
    (h : (daily A dA i r').Hall (A.alcove dA))
    (al : (B.usingLabels A.D).WTReady) (ar : A.WTReady)
    (dl : dB.Valid) (dr : dA.Valid)

def season :
    Season B A dB dA i (A.chamber dA) (r.rollChord A B f) .id a b where
  center := _
  hall := daily A dA i r'
  coherent := h
  left :=
    { year := q
      shift := _
      path := p
      door := l
      valid := fun y => daily_valid al dl y
      admitted := h.valid }
  right :=
    { year := r'
      shift := 0
      path := .refl _
      door := h.enters
      valid := fun y => daily_valid (A := A.usingLabels A.D) ar dr y
      admitted := h.valid }


theorem compares [EAPI R.k] (e : (S.profile i).Aux → ℕ) (x)
    (pay : p.pull (q.2.1.legend i e x) =
          ((R.p : ℚ) ^ wordDim v) •
            r'.2.1.legend i e (x.post (bounded.turned _ _ _ u v g.src g.dst le) rfl)) :
    (season q r' l h al ar dl dr).Compares (.scale ((R.p : ℚ) ^ wordDim v))
      e e x (x.post (bounded.turned _ _ _ u v g.src g.dst le) rfl) := by
  intro j
  change (daily A dA i r').Tunes (A.alcove dA) j
    (p.pull (q.2.1.legend i e x)) ((Node.Roof.refl _).pull (r'.2.1.legend i e
      (x.post (bounded.turned _ _ _ u v g.src g.dst le) rfl))) _

  apply h.scale
  rw [pay, Node.Roof.pull_refl, map_smul]

end Turntable
end Wall.WT
end OAI.NumberTheory.Langlands.LatticeModifications
