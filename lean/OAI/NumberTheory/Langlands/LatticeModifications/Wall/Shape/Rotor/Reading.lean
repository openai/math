module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor.Layer
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.CrossingTurn

/-!
# Rotation: also transport the reading

Covariance through current sharpened for reading picks.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor
open Canal
open _root_.CategoryTheory AG Space
variable {R : Roster} {S : Shape R} (r : S.Rotor)

def ReadsBack {O : Layer S} {D} (p : Reading D O) (q : Reading D (r.layer O)) : Prop :=
  ∀ ⦃A : R.Alg⦄ [PerfectRing A R.p] (i : Inspector r.dst A),
    ∃ j, (Canal.wheel r).current.star j i ∧ ∀ d, q.pick i d = p.pick j d

class GimbalAPI (R : Roster) : Prop where
  reads [Subsingleton R.I] {S : Shape R} {r : S.Rotor} (m : r.Mild)
    {O : Layer S} {D} (p : Reading D O) : ∃ q, r.ReadsBack p q

variable [Subsingleton R.I] [GimbalAPI R]
variable {r} (m : r.Mild) (O : Layer S) {D} (p : Reading D O)

def Mild.reading : Reading D (r.layer O) :=
  (GimbalAPI.reads m p).choose

lemma Mild.reading_star {A : R.Alg} [PerfectRing A R.p] (i : Inspector r.dst A) :
    ∃ j, (Canal.wheel r).current.star j i ∧ ∀ d, (m.reading O p).pick i d = p.pick j d :=
  (GimbalAPI.reads m p).choose_spec i

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor
