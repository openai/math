module

public import OAI.NumberTheory.Langlands.LatticeModifications.WordDim
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor.Match
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor.Responds
public import OAI.NumberTheory.Langlands.LatticeModifications.Ahead
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkCH.Rotation
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WTProgram.Tilt
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.WTReady.Gate


/-! # Rotation tilt API

`MarkCH.rotation` is a forward uncorrected push of cycles. We use its
inverse here, and state explicitly the scale factor.
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Ordnance

abbrev Shape.Rotor.rollChord {R : Roster} {S : Shape R}
    (r : S.Rotor) (A : Ordnance S) (B : Ordnance r.dst)
    {τ ρ : Type} (f : (τ → ℚ) →ₗ[ℚ] (ρ → ℚ)) :
    Chord (B.usingLabels A.D) τ A ρ :=
  ⟨r.Responds id,f,False⟩

class WTRotationAPI (R : Roster) [BM (Space R.k)] [WTProgram R] : Prop where
  tilt
    {S : Shape R} (r : S.Rotor)
    (A : Ordnance S) (B : Ordnance r.dst)
    (a : A.WTReady) (b : (B.usingLabels A.D).WTReady)
    (m : r.Match A (B.usingLabels A.D))
    {σ τ : Type} [Finite σ] [Finite τ]
    {dA : Dial S σ} {dB : Dial r.dst τ}
    (hdA : dA.Valid) (hdB : dB.Valid)
    {f} (incl : (r.symm.dial dB).Includes dA f)
    (i : R.I) (u v : List (Step R.n R.E)) (h : (r.wheel i).Ahead u v)
    (j : ℕ) (e : (S.profile i).Aux → ℕ) :
    WTProgram.Tilt A B dA dB i j e e (A.alcove dA) (r.rollChord A B f) .id
      (.scale ((R.p : ℚ)^wordDim v))
      ((MarkCH.rotation A.D.wtRep u v h.src h.dst).symm.toLinearMap)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
