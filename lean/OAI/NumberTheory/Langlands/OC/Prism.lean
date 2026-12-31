module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fits
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Twist
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Prism: a graded change of bundles

An elementary structure used for Paper 1 OC persistence.
Sends bundles to bundles with dependence on the grade; acts as a
tensor functor, the equations on composition only required on same-grade
arrows. Also compatible with budgets under a change of twists.
We will instantiate with strong maps (no grade dependence) and
the rescaling with ribbons.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections


structure Prism (R S : Arith) (c : ℝ) where
  send : ℕ → R.Bundle → S.Bundle
  map (n m : ℕ) (A B : R.Bundle) :
    Mor A.gen B.gen → Mor (send n A).gen (send m B).gen
  neutral (n : ℕ) (A : R.Bundle) : A.Neutral → (send n A).Neutral
  rank (n : ℕ) (A : R.Bundle) : (send n A).rank = A.rank * c ^ n
  id (n : ℕ) (A : R.Bundle) : map n n A A (aid _) = aid _
  add (n m : ℕ) (A B : R.Bundle) (f g) :
    map n m A B (f + g) = map n m A B f + map n m A B g
  seq {n m k : ℕ} (h : n = m) (h' : m = k) (A B C : R.Bundle) (f g) :
    map n k A C (f ≫ₐ g) = map n m A B f ≫ₐ map m k B C g
  unit : IsoA S.unit.gen (send 0 R.unit).gen
  mul (n m : ℕ) (A B : R.Bundle) :
    IsoA ((send n A).gen ⊗ₒ (send m B).gen) (send (n+m) (A.tensor B)).gen
  fits_unit : S.unit.Fits (send 0 R.unit) unit
  fits_mul (n m : ℕ) (A B : R.Bundle) :
    ((send n A).tensor (send m B)).Fits (send (n+m) (A.tensor B)) (mul _ _ _ _)
  tensor {n m k l : ℕ} (h : n = k) (h' : m = l)
      (A B C D : R.Bundle) (f g) :
    map n k A C f ⊗ₐ map m l B D g ≫ₐ (mul _ _ _ _).hom =
      (mul _ _ _ _).hom ≫ₐ map (n+m) (k+l) (A.tensor B) (C.tensor D) (f ⊗ₐ g)
  assoc (n m k : ℕ) (A B C : R.Bundle) :
    (mul n m A B).hom ▷ₐ (send k C).gen ≫ₐ (mul _ _ _ _).hom ≫ₐ
      map (n+m+k) (n+(m+k)) ((A.tensor B).tensor C) (A.tensor (B.tensor C))
        (tAssoc A.gen B.gen C.gen).hom =
      (tAssoc _ _ _).hom ≫ₐ (send n A).gen ◁ₐ (mul m k B C).hom ≫ₐ (mul _ _ _ _).hom
  braid (n m : ℕ) (A B : R.Bundle) :
    (mul n m A B).hom ≫ₐ
      map (n+m) (m+n) (A.tensor B) (B.tensor A) (tBraid A.gen B.gen).hom =
      (tBraid _ _).hom ≫ₐ (mul m n B A).hom
  lUnit (n : ℕ) (A : R.Bundle) :
    unit.hom ▷ₐ (send n A).gen ≫ₐ (mul _ _ _ _).hom ≫ₐ
      map (0+n) n (R.unit.tensor A) A (tLUnit A.gen).hom =
        (tLUnit (send n A).gen).hom
  rUnit (n : ℕ) (A : R.Bundle) :
    (send n A).gen ◁ₐ unit.hom ≫ₐ (mul _ _ _ _).hom ≫ₐ
      map (n+0) n (A.tensor R.unit) A (tRUnit A.gen).hom =
        (tRUnit (send n A).gen).hom
  twist : R.Twist → S.Twist
  twist_add (D E : R.Twist) : twist (D + E) = twist D + twist E
  mono : Monotone twist
  degree (D : R.Twist) : (twist D).deg = c * D.deg
  lub (D E F : R.Twist) : IsLUB {D.form, E.form} F.form →
    IsLUB {(twist D).form, (twist E).form} (twist F).form
  budget {n m : ℕ} (h : n = m) {A B : R.Bundle} {f D} : A.Budget B f D →
    (send n A).Budget (send m B) (map n m A B f) (twist D)

variable {R S : Arith} {c : ℝ} (p : Prism R S c)

namespace Prism

def scalar (f : Mor R.unit.gen R.unit.gen) : Mor S.unit.gen S.unit.gen :=
  p.unit.hom ≫ₐ p.map 0 0 R.unit R.unit f ≫ₐ p.unit.inv

structure Facet (n : ℕ) (X : S.Bundle) where
  src : R.Bundle
  iso : IsoA X.gen (p.send n src).gen
  fits : X.Fits (p.send n src) iso

namespace Facet

def leaf (n : ℕ) (A : R.Bundle) : p.Facet n (p.send n A) :=
  ⟨A, .refl _, .refl _⟩

def one : p.Facet 0 S.unit := ⟨R.unit, p.unit, p.fits_unit⟩

variable {p} {n m k l : ℕ} {X Y Z T : S.Bundle}
variable (x : p.Facet n X) (y : p.Facet m Y) (z : p.Facet k Z) (t : p.Facet l T)

@[instance_reducible]
def pair : p.Facet (n+m) (X.tensor Y) where
  src := x.src.tensor y.src
  iso := (x.iso.tensor y.iso).trans (p.mul _ _ _ _)
  fits := (x.fits.tensor y.fits).trans (p.fits_mul _ _ _ _)

def map (f : Mor x.src.gen y.src.gen) : Mor X.gen Y.gen :=
  x.iso.hom ≫ₐ p.map n m x.src y.src f ≫ₐ y.iso.inv

theorem budget (h : n = m) {f D} (hf : x.src.Budget y.src f D) :
    X.Budget Y (x.map y f) (p.twist D) := by
  simpa only [map, zero_add, add_zero] using
    x.fits.hom.budget.seq ((p.budget h hf).seq y.fits.inv.budget)

theorem id : x.map x (aid _) = aid _ := by simp [map, p.id]

theorem add (f g) : x.map y (f + g) = x.map y f + x.map y g := by
  simp [map, p.add, Mor.add_seq, Mor.seq_add]

theorem seq (h : n = m) (h' : m = k) (f g) :
    x.map z (f ≫ₐ g) = x.map y f ≫ₐ y.map z g := by
  rw [map, p.seq h h' _ y.src]
  simp [map]

private theorem square (f) :
    x.map y f ≫ₐ y.iso.hom = x.iso.hom ≫ₐ p.map n m x.src y.src f := by simp [map]

private theorem of_square {f g}
    (h : x.iso.hom ≫ₐ p.map n m x.src y.src f = g ≫ₐ y.iso.hom) :
    x.map y f = g := by
  rw [map, ← Mor.seq_assoc, h]
  simp

theorem tensor (h : n = k) (h' : m = l) (f g) :
    (x.pair y).map (z.pair t) (f ⊗ₐ g) = x.map z f ⊗ₐ y.map t g := by
  apply of_square
  dsimp only [pair, IsoA.trans, IsoA.tensor]
  rw [Mor.seq_assoc, ← p.tensor h h', raₐ% tMap_seq_tMap,
    raₐ% tMap_seq_tMap, square, square]

theorem braid :
    (x.pair y).map (y.pair x) (tBraid x.src.gen y.src.gen).hom = (tBraid X.gen Y.gen).hom := by
  apply of_square
  dsimp only [pair, IsoA.trans, IsoA.tensor]
  rw [Mor.seq_assoc, p.braid, raₐ% tBraid_nat]

private theorem split_left {A B C D E : S.G}
    (f : Mor A B) (g : Mor B C) (h : Mor D E) :
    (f ≫ₐ g) ⊗ₐ h = f ⊗ₐ h ≫ₐ g ▷ₐ E := by
  rw [tMap_seq_tMap, Mor.seq_aid]

private theorem split_right {A B C D E : S.G}
    (f : Mor A B) (g : Mor C D) (h : Mor D E) :
    f ⊗ₐ (g ≫ₐ h) = f ⊗ₐ g ≫ₐ B ◁ₐ h := by
  rw [tMap_seq_tMap, Mor.seq_aid]

theorem assoc :
    ((x.pair y).pair z).map (x.pair (y.pair z)) (tAssoc x.src.gen y.src.gen z.src.gen).hom =
      (tAssoc X.gen Y.gen Z.gen).hom := by
  apply of_square
  dsimp only [pair, IsoA.trans, IsoA.tensor]
  rw [split_left, split_right]
  simp only [Mor.seq_assoc]
  rw [p.assoc, raₐ% tAssoc_nat]

theorem lUnit :
    ((one p).pair x).map x (tLUnit x.src.gen).hom = (tLUnit X.gen).hom := by
  apply of_square
  dsimp only [one, pair, IsoA.trans, IsoA.tensor]
  rw [← wl_seq_wr, Mor.seq_assoc, Mor.seq_assoc, p.lUnit]
  exact tLUnit_nat x.iso.hom

theorem rUnit :
    (x.pair (one p)).map x (tRUnit x.src.gen).hom = (tRUnit X.gen).hom := by
  apply of_square
  dsimp only [one, pair, IsoA.trans, IsoA.tensor]
  rw [← wr_seq_wl, Mor.seq_assoc, Mor.seq_assoc, p.rUnit]
  exact tRUnit_nat x.iso.hom

end Facet
end Prism
end OAI.NumberTheory.Langlands.OC
