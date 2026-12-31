module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RotationAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.RotationInject
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Almanac.Sound
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Almanac.Recut.RecutTilt

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace WT.Almanac
open AG AG.Space Ordnance

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)]

/-- Finite rotation specification. -/
structure Rolls (p : Almanac R) : Prop where
  recut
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
    p.Recut A B dA dB i j e e (A.alcove dA) (r.rollChord A B f) .id
      (.scale ((R.p : ℚ)^wordDim v)) (v.length + ·)
      (fun _ x => x.post (bounded.turned _ _ _ u v h.src h.dst le_rfl) rfl)

variable [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]
    [R.Valid] [ChowPointAPI R.k] [ProperCancel (Space R.k)] {p : Almanac R}

lemma Rolls.api (H : p.Rolls) (V : p.Sound) :
    letI := p.program
    WTRotationAPI R := by
  let := p.program
  constructor
  intro S r A B a b m σ τ fs ft dA dB hdA hdB f incl i u v h j e
  exact (H.recut r A B a b m hdA hdB incl i u v h j e).tilt (V a) (V b) hdA hdB
    (fun _ => MarkCH.rotation_symm_inject _ u v h.src h.dst le_rfl)

end WT.Almanac
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
