module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WTProgram.Tilt
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.WTReady.Gate

/-!
# WT Tilt from a coarser retagging

Here the API. Proof via almanac signature relaying.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall


namespace Wall

open AG Ordnance

namespace Ordnance

variable {R : Roster} {S : Shape R} (A B : Ordnance S)

def called (x : (B.usingLabels A.D).Call) (y : A.Call) : Prop :=
  x = ⟨y.F, y.t, y.p, y.d⟩

abbrev recall {σ τ : Type} (f : (τ → ℚ) →ₗ[ℚ] σ → ℚ) :
    Chord (B.usingLabels A.D) τ A σ :=
  ⟨A.called B, f, False⟩

end Ordnance

class WTCoarsenAPI (R : Roster) [BM (Space R.k)] [WTProgram R] : Prop where
  tilt {S : Shape R} (A B : Ordnance S) :
    A.WTReady → (B.usingLabels A.D).WTReady →
    A.floor = B.floor → A.depth = B.depth → B.N = (fun _ => some 1) →
    ∀ {σ τ : Type} [Finite σ] [Finite τ] {dA : Dial S σ} {dB : Dial S τ} {f},
    dA.Valid → dB.Valid → dB.Includes dA f →
    ∀ i j e, WTProgram.Tilt A B dA dB i j e e (A.alcove dA)
      (A.recall B f) .id .equal .id

namespace WTProgram

variable {R : Roster} {S : Shape R} [BM (Space R.k)] [WTProgram R]
  {A B : Ordnance S}
  {σ τ : Type} [Finite σ] [Finite τ] {dA : Dial S σ} {dB : Dial S τ}

-- Analogous to WTProgram.Tilt.TiltScale.
lemma Tilt.recall_eq {i j e f}
    (h : Tilt A B dA dB i j e e (A.alcove dA) (A.recall B f) .id .equal .id)
    {μ ν a}
    (t : ((B.usingLabels A.D).alcove dB).Trusted μ)
    (u : (A.alcove dA).Trusted ν)
    (up : ((B.usingLabels A.D).alcove dB).FromBelow (A.alcove dA) (A.called B) f a μ ν)
    (z) :
    run A dA i j e ν z = a * run (B.usingLabels A.D) dB i j e μ z := by
  rw [h t u (Interval.listener u (by simp)) up u.selfBelow]
  simp [Interval.ratio]

end WTProgram
end Wall
end OAI.NumberTheory.Langlands.LatticeModifications
