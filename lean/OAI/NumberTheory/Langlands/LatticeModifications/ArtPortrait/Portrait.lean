module

public import OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait.Print
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Amplitude
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Valid

/-!
# Portraits

The amplitude hypothesis on proper marked pieces (Pressure, Sampling) can be
read literally: after dividing out frames these pieces are proper in perfection;
restrict the line in question to this quotient. If a positive multiple of the
restriction is ample, then we have the desired sections property used by Rain.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait

open AG Space _root_.CategoryTheory

section
variable {k : Type} [Field k] {X Y : Space k} {G : GD X} {f : X ⟶ Y}

/-- Proper scheme, in perfection (covered by PQP opens). -/
structure House (X : Space k) : Prop where
  qcSep : QcSepScheme X
  closed : UniversallyClosed X.toPt
  localPQP (x : X.Pt) : ∃ (U : Space k) (i : U ⟶ X),
    OpenImm i ∧ x ∈ Set.range (ptMap i) ∧ PerfectQP U

def Honest (G : GD X) (f : X ⟶ Y) : Prop :=
  ∀ {A} (x y : X A), f.app x = f.app y → ∃! a, G.Edge a x y

/-- Positive rational amplitude test on the space of orbits. -/
def Lit (F : G.Map (GD.discrete Y) f) (L : EPicR G) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ M : ELine (GD.discrete Y),
    Ample M.val ∧ EPicR.pull F (EPicR.cls M) = n • L

end

open Wall Shape

variable {R : Roster} {S : Shape R} {D : Setting R} {O : Layer S}
variable {Y : Special O}

structure Scene (Y : Special O) (D : Setting R) where
  r : Reading D O
  s : Y.gd.Pixel
  a : ℕ
  d : D.Stone

namespace Scene
variable (p : Scene Y D)

abbrev piece : MarkerPiece Y D := p.r.piece p.s p.a p.d

abbrev Frame := p.piece.space

abbrev Plate := Print p.piece.gd

abbrev hang : p.Frame ⟶ p.Plate := publish p.piece.gd

end Scene

/-!
* `p.Frame`, the true framed space in Rain.Piece
* `p.Plate`, the Zariski quotient after unframing (`p.hang`)
* `relay p.piece.gd`, this map, at the level of groupoids
-/

structure Display (p : Scene Y D) : Prop where
  proper : House p.Plate
  perfect : IsPerfect R.p p.Plate
  surj : ZarSurj p.hang
  respects {A : R.Alg} {x y : p.Frame A} {u} : p.piece.gd.Edge u x y →
    p.hang.app x = p.hang.app y
  honest : Honest p.piece.gd p.hang
  pic : Function.Bijective (EPic.pull (relay p.piece.gd))
  picR : Function.Bijective (EPicR.pull (relay p.piece.gd))

/-- The restriction is a rational ample class on the proper piece.
Here `Lit`: some positive multiple is represented by an ample line.
Use discrete equivariance on the plate (no extra condition).
-/
def Sunny (p : Scene Y D) (x : EPicR p.s.gd) : Prop :=
  Lit (relay p.piece.gd) (EPicR.pull (p.r.sliceMap p.s p.a p.d) x)

structure Exhibit (Y : Special O) (D : Setting R) : Prop where
  display (p : Scene Y D) : Display p
  ample {r : Reading D O} {s : Y.gd.Pixel} {x : EPicR s.gd} {a : ℕ} :
    S.Eclipses a → Dense {d | Sunny ⟨r,s,a,d⟩ x} → r.PieceAmple s x

end OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait
