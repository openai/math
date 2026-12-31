module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor.Deploy
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Tiller

/-!
# Rotation tiller
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor.Match

open _root_.CategoryTheory AG

variable {R : Roster} {S : Shape R} {r : S.Rotor}
  {A : Ordnance S} {B : Ordnance r.dst}
  {O : Layer S} {M : Model O A.T} {m : ℕ}

def lever (H : r.Match A B) (le : (m : ℕ∞) ≤ O.level) (s : M.FlexLift A.N) :
    (H.aspect M le).Tiller r.input s where
  rel := Spun r M le
  unique h k _ := h.unique k
  natural f _ _ _ _ _ h := h.map f
  comp h k := k.mul h
  nominal e := by
    have x := H.aspect_spun M le e
    rw [Model.input_eq] at x
    exact x
  run h := by
    obtain ⟨ha,hq,e⟩ := h.drives
    have g := Spun.of_lift r le ha e.symm
    exact ⟨_,g,g.fits_right,r.allowed_input hq,g.transports.symm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor.Match
