module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Film

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Film

open AG Filter

variable {R : Roster} {D : Setting R} {S : Shape R}

def Burn (X : Film D S) (L : EPicR X.Y.gd) (B : Set R.I) : Prop :=
  ∃ (a : ℕ) (q : Eon) (g : q.Valid (S.arrow B) a)
    (e : (X.O.level : ℕ∞) ≤ q.l),
    X.Tempered g.brooch e B ∧ X.PassesRaw g.brooch e B L

def CanBurn (X : Film D S) (L : EPicR X.Y.gd) : Prop :=
  ∀ B, X.Burn L B

lemma Temperate.burn {X : Film D S} (t : X.Temperate)
    {L : EPicR X.Y.gd} {B : Set R.I}
    (pass : ∃ᶠ a in atTop, ∃ᶠ q in Eon.high,
      ∀ (h : q.Valid (S.arrow B) a) (e : (X.O.level : ℕ∞) ≤ q.l),
        X.Tempered h.brooch e B → X.PassesRaw h.brooch e B L) :
    X.Burn L B := by
  obtain ⟨a,p,w⟩ := (pass.and_eventually (t B)).exists
  obtain ⟨q,f,h,e,u⟩ := (p.and_eventually w).exists
  exact ⟨a,q,h,e,u,f h e u⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Film
