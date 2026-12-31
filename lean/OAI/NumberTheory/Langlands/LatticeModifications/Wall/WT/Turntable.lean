module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RotationAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.RotationInject
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Post.Session
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Seal

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

/-!
Precise rotation doors.
Use `HomeHall` at sufficiently high year to obtain full-coherence sessions.
-/

namespace WT
open AG Mint Lamp Ordnance Filter

variable (R : Roster)
  [ChowBM R.k] [Biv (Space R.k)] [ReelBase R] [ReelLegend R]

def Turntable :=
  ∀ {S : Shape R} (r : S.Rotor)
    (A : Ordnance S) (B : Ordnance r.dst)
    (_ : A.WTReady) (_ : (B.usingLabels A.D).WTReady)
    (_ : r.Match A (B.usingLabels A.D))
    {σ τ : Type} [Finite σ] [Finite τ]
    {dA : Dial S σ} {dB : Dial r.dst τ}
    (_ : dA.Valid) (_ : dB.Valid)
    {f} (_ : (r.symm.dial dB).Includes dA f)
    (i : R.I) (u v : List (Step R.n R.E)) (g : (r.wheel i).Ahead u v)
    {a b} (le : v.length + a ≤ b)
    (q : Years r.dst a B.floor),
    ∀ᶠ y : Years S b A.floor in atTop, ∃ p,
      Post.Door B
        (homePost (B.usingLabels A.D) dB q.2.1 i Unit)
        (homePost A dA y.2.1 i Unit)
        (r.rollChord A B f) (-(v.map Step.charge).sum) p ∧
      ∀ (e : (S.profile i).Aux → ℕ) x,
        p.pull (q.2.1.legend i e x) =
          ((R.p : ℚ) ^ wordDim v) •
            y.2.1.legend i e (x.post (bounded.turned _ _ _ u v g.src g.dst le) rfl)

end WT
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
