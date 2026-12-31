module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Boards
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Tow
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RotationAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor.Match.Plain
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Halo

/-!
# Master canal seam for rotation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

open _root_.CategoryTheory AG Space Shape Ordnance Filter

def wheel {R : Roster} {S : Shape R} (r : S.Rotor) : Tow S r.dst where
  rel _ x y := y = (r.matrix ⊤).app x
  dot c d := r.Halo c d

class Wheelways (R : Roster) [Subsingleton R.I] : Prop where
  narrow {S : Shape R} {r : S.Rotor} (m : r.Mild) (T : Trait r.dst) :
    Narrow (wheel r).current T
  runs {S : Shape R} {r : S.Rotor} {A : Ordnance S} {B : Ordnance r.dst}
    (m : r.Match A B) {O : Layer S} (M : Model O A.T)
    {n : ℕ} (le : (n : ℕ∞) ≤ O.level) :
    Runs (wheel r).current (m.aspect M le)
  passage {S : Shape R} (r : S.Rotor) {i u v} (h : (r.wheel i).Ahead u v)
    (A : Ordnance S) (B : Ordnance r.dst)
    (a : A.WTReady) (b : (B.usingLabels A.D).WTReady)
    (m : r.Match A (B.usingLabels A.D))
    {σ τ : Type} [Finite σ] [Finite τ]
    {dA : Dial S σ} {dB : Dial r.dst τ} {f} (incl : (r.symm.dial dB).Includes dA f) :
    Passage ((B.usingLabels A.D).alcove dB) (A.alcove dA) (r.rollChord A B f)
      (wheel r).current ∧
    ∀ Y, ∀ᶠ n : ℕ in atTop, ∀ (k : ℕ) (le : (n : ℕ∞) ≤ k),
      Conveys ((B.usingLabels A.D).alcove dB) (A.alcove dA) (r.rollChord A B f)
        (wheel r).current (wheel r).dot
        (m.aspect (A.trivial (.plain S k)) le) Y

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
