module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Amplitude
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Hasse
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Film.Sundog.Passes
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.PieceClosure

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Rig

open AG Rain

variable {R : Roster} {S : Shape R} {N : Ordnance S} {X : N.Rig}
    {s : X.farm.special.gd.Pixel} {L : EPicR s.gd}

lemma passes_full
    (g : N.Armed) (rat : RealCoeff.Rational L) (gen : X.r.PieceGenerated s L) :
    ∃ (a : ℕ) (q : Eon) (h : q.Valid (S.arrow Set.univ) a)
      (e : (X.O.level : ℕ∞) ≤ q.l),
      h.brooch.Tempered X e Set.univ ∧ h.brooch.Passes X e s.set Set.univ L := by
  let P : Film N.D S := ⟨X.O,X.r,X.farm.special⟩
  obtain ⟨a,q,h,e,t,p⟩ := (P.sun X.nice.layer (g.policy.day X).chart).2.passes rat gen
  exact ⟨a,q,h,e,⟨⟨t.taut,t.op,t.stable⟩,t.firm,t.chart,t.charted,t.fresh,t.piece⟩,p⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Rig
