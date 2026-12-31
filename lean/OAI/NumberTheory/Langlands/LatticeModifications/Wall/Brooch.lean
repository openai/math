module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clasp
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Quiver
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FogLamp
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid.Spell

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Rain

variable {R : Roster} {S : Shape R}


open Space Shape
variable {B : Set R.I} {a : ℕ} {q : Eon}

/-- The clasp from the radius-`a` sign (a lease: truncated markers over raw atlas),
for slots `B`. -/
def Eon.Valid.brooch (h : q.Valid (S.arrow B) a) : Clasp S where
  l := q.l
  Z := pb (pb.snd .. : h.sign ⟶ _) (S.aim B _)
  f := pb.snd ..
  act := ((S.arrow B).deliver h.fits h.sign_safe).pull (S.aimMap B _)
  U := ((R.arrow B).keystone q.t).comap (R.aim B)
  rel _ i z := (S.forget le_top).app i.x = z.1.2 ∧
    ∃ b, b.inspector = i.aim B ∧ Badge.Seals b z.1.1


open Filter

/-- Hasse criterion reading geometry for the concrete markers. -/
structure Rainbows (S : Shape R) : Prop where
  firm (B : Set R.I) : ∀ᶠ a in atTop, ∀ q : Eon, ∀ h : q.Valid (S.arrow B) a,
    h.brooch.Firm B
  taut {D : Setting R} {O : Screen D S} (hv : O.Valid)
    {B : Set R.I} {a : ℕ} {q : Eon} (h : q.Valid (S.arrow B) a) (e : (O.level : ℕ∞) ≤ q.l) :
    h.brooch.Taut O e
  full {D : Setting R} {O : Screen D S} (hv : O.Valid) (a : ℕ) :
    ∀ᶠ q in Eon.high, ∀ (h : q.Valid (S.arrow Set.univ) a) (e : (O.level : ℕ∞) ≤ q.l),
      h.brooch.Singleton O e

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
