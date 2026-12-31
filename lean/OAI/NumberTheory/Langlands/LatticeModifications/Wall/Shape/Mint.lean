module

public import OAI.NumberTheory.Langlands.AG.RealCoeff.RealCoeffRat
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.ArborCanopy
public import OAI.NumberTheory.Langlands.LatticeModifications.Tether
public import OAI.NumberTheory.Langlands.LatticeModifications.SocketLat
public import OAI.NumberTheory.Langlands.LatticeModifications.RelPic
public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Price
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Vein

/-!
# Contract: producing one Vein by relative determinant powers

Input: one cable on the full-level canopy, with one wire. The hypotheses require
large Frobenius exponent relative to its bound, and a tether past twice that bound.
The billed class must equal the pullback of a given price.

Output: a Vein on the given finite-level stage, with signatures and pricing that
read correctly on **all** canopy lifts. Arcs may be tested over perfect valuation rings.
-/

@[expose] public section
noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
open AG Space Hasse

variable {R : Roster} {S : Shape R} {X : Space R.k} {G : GD X}
  {l n D b : ℕ} {f : X ⟶ S.atlas l} {F : G.Map (S.gd l) f}

namespace Mint

variable (z : Cable R.p (canopyGd F) n Unit 1 D)

def pair {A : CommAlgCat.{0} R.k} [PerfectRing A R.p] (x : canopy f A) :
    Pair R.p D n A :=
  ⟨Lat.std _ _ _, Gauge.im () (z.T x)⟩

def billed : ℚ ⊗[ℤ] EPic (canopyGd F) :=
  ((R.p : ℚ)^D / ((R.p : ℚ)^D - 1)) • (z.pass.rel ()).relPic (z.socket.std ())

/-- The Vein matches signatures and prices on the canopy. -/
structure Matches (v : Vein G (Sig b n)) : Prop where
  margin {A : CommAlgCat.{0} R.k} [PerfectRing A R.p] (x : canopy f A) :
    (pair z x).Margin b
  sig {K : Type} [Field K] [Algebra R.k K] [ZeroCast K R.p] [PerfectRing K R.p]
      (x : canopy f (CommAlgCat.of R.k K)) :
    (pair z x).HasSig (v.sig (point ((canopy.down f).app x) ⊥))
  price (A : ValEnv R.k) [PerfectRing A.R R.p] [PerfectRing A.K R.p] (x : canopy f A.R) :
    ∃ t : (pair z x).Price (v.sig (point ((canopy.down f).app x) ⊥)) (fun a => A.val (A.ι a)),
      t.budget.normal = v.pay A ((canopy.down f).app x)

def Bound (l' w : ℕ) : Prop :=
  ∀ {A : CommAlgCat.{0} R.k} [PerfectRing A R.p] (x y : canopy f A),
    (canopy.down f).app x = (canopy.down f).app y → Gauge.Tether l' w (z.T x) (z.T y)

end Mint

/-- Vein minting. -/
def MintAPI (R : Roster) : Prop :=
  ∀ {S : Shape R} {X : Space R.k} {G : GD X} [PerfectLocal R.p X] [PerfectLocal R.p G.arr]
    {l n D b w : ℕ} {f : X ⟶ S.atlas l} {F : G.Map (S.gd l) f}
    (z : Cable R.p (canopyGd F) n Unit 1 D) (c : ℚ ⊗[ℤ] EPic G),
    w+4 ≤ b → 4*(2*b+1) < R.p^D → 2*w+2 ≤ l → Mint.Bound z l w →
    Mint.billed z = EPic.pullQ (canopy.downMap F) c →
    ∃ v : Vein G (Sig b n), v.Valid ∧ v.horiz = RealCoeff.ratIn c ∧ Mint.Matches z v

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
