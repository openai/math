module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Sundog
import OAI.NumberTheory.Langlands.AG.GD.Refract

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG AG.Space _root_.CategoryTheory Shape

variable {R : Roster} {S : Shape R}
open Ordnance GD Rain

variable {D : Setting R} {X : Film D S}
  {s : X.Y.gd.Pixel} {L : EPicR s.gd}

lemma Film.Sundog.passes
    (h : X.Sundog) (rat : RealCoeff.Rational L) (gen : X.r.PieceGenerated s L) :
    ∃ (a : ℕ) (q : Eon) (g : q.Valid (S.arrow Set.univ) a)
      (e : (X.O.level : ℕ∞) ≤ q.l),
      X.Tempered g.brooch e Set.univ ∧ X.Passes g.brooch e s.set Set.univ L := by
  obtain ⟨a,q,g,e,t,w⟩ := h s L rat gen
  refine ⟨a,q,g,e,t,fun d y key => ?_⟩
  refine GD.flare (X.leaveMap g.brooch e) (Set.mapsTo_preimage _ _) (fun _ h => h.2)
    (w d _ rfl _) (Film.stable_home t.taut d) ?_
  exact Film.key_subset key

lemma Film.Sundog.passesRaw
    (h : X.Sundog) {L : EPicR X.Y.gd}
    (rat : RealCoeff.Rational L)
    (gen : X.r.PieceGenerated (⊤ : X.Y.gd.Pixel) (EPicR.pull (X.Y.gd.redMap Set.univ) L)) :
    ∃ (a : ℕ) (q : Eon) (g : q.Valid (S.arrow Set.univ) a)
      (e : (X.O.level : ℕ∞) ≤ q.l),
      X.Tempered g.brooch e Set.univ ∧ X.PassesRaw g.brooch e Set.univ L := by
  obtain ⟨a,q,g,e,t,w⟩ := h ⊤ (EPicR.pull (X.Y.gd.redMap (⊤ : X.Y.gd.Pixel).set) L) (rat.map (EPic.pull _)) gen
  refine ⟨a,q,g,e,t,fun d y key => ?_⟩
  have k := w d (X.home g.brooch e d) (by simp) (by intro; simp)
  erw [Crystal.pull_restrict] at k
  exact k.flammable (Film.stable_home t.taut d) (Film.key_subset key)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
