module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Axle.Read

/-!
# Axle for rotating spindles
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open OAI.ArithmeticGeometry.Langlands OAI.NumberTheory.Langlands FF Filter Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Axle

open Costume Matrix Play Index PlusSt PlusSt
open scoped Matrix.Norms.Elementwise
open Spindle Paint Disc

variable {p : ℕ} [Fact p.Prime] [Theory]
variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ}

/-- Window-independent period data, after masking and restriction of scalars. -/
structure Mill (p : ℕ)[Fact p.Prime](I : Type)[Fintype I][DecidableEq I](k : ℕ) where
  blade : Matrix I I (Poly p)
  back : Matrix I I (Poly p)
  front : blade * back = axleT p ^ k • 1
  rear : back * blade = axleT p ^ k • 1
  frob : Matrix I I ℚ_[p]
  phi : blade.map (PlusSt.phi p) = blade * frob.map (algebraMap _ _)
  unit : IsUnit frob
  mon : Matrix I I ℚ_[p]
  diff : blade.map (diff p) = -(blade * mon.map (algebraMap _ _))

section
omit [Theory] [Fintype I]
variable {R S : Type} [Semiring R] [Semiring S] {F : Type} [FunLike F R S] [RingHomClass F R S]

lemma send_one (f : F) : (1 : Matrix I I R).map f = 1 :=
  Matrix.map_one _ (_root_.map_zero f) (_root_.map_one f)

omit [DecidableEq I] in
lemma send_scale (f : F) (r : R) (A : Matrix I I R) :
    (r • A).map f = f r • A.map f :=
  Matrix.ext fun _ _ => _root_.map_mul f _ _

omit [DecidableEq I] in
lemma send_const {A : Type}[CommSemiring A][Algebra A R][Algebra A S]
    (f : R →ₐ[A] S) (X : Matrix I I A) :
    (X.map (algebraMap A R)).map f = X.map (algebraMap A S) :=
  Matrix.ext fun _ _ => f.commutes _

end

namespace Mill

variable (M : Mill p I k)

def Root (beds : Gp p → Dress p I) : Prop :=
  ∀ᶠ g in 𝓝 1, ∃ A : Matrix I I ℚ_[p],
    A.map (algebraMap _ _) * M.blade.map (PlusSt.galois p g) = M.blade ∧
    ∀ n ε, 0 < ε → ∃ D : Matrix I I ℤ,
      ‖D.map (Int.castRingHom ℚ_[p]) - A‖ ≤ ε ∧
      ∀ i h, (beds g).act n (Pi.single h 1) i = D i h

variable (d : Deck) (j : Stroke p)

def spokes := M.blade.map (glance d j)
def rims := M.back.map (glance d j)

lemma outer : M.spokes d j * M.rims d j = brush j (spoke p d) ^ k •1 := by
  rw [spokes, rims, ← Matrix.map_mul, M.front, send_scale, send_one, _root_.map_pow, glance_T]

lemma inner : M.rims d j * M.spokes d j = brush j (spoke p d) ^ k • 1 := by
  rw [spokes, rims, ← Matrix.map_mul, M.rear, send_scale, send_one, _root_.map_pow, glance_T]

variable {d j} {e : Deck}

lemma restrict [WittData] (h : Fleck j) (l : e ≤ d) :
    (M.spokes d j).map (pour l) = M.spokes e j :=
  Matrix.ext fun _ _ => pour_glance h l _

lemma across (h : Fleck j) (l : Region.Fits ((p : ℝ) ^ (1 : ℤ)) d.region e.region) :
    (M.spokes d j).map (B.phi p _ 1 l) = M.spokes e j * M.frob.map (algebraMap _ _) := by
  trans (M.blade.map (PlusSt.phi p)).map (glance e j)
  · exact Matrix.ext fun _ _ => phi_glance h l _
  rw [M.phi, Matrix.map_mul, send_const]; rfl

lemma rooted (g : Gp p) (A : Matrix I I ℚ_[p])
    (r : A.map (algebraMap _ _) * M.blade.map (PlusSt.galois p g) = M.blade) :
    A.map (algebraMap _ _) * M.spokes d (gstroke g) = M.spokes d 1 := by
  have h : M.spokes d (gstroke g) = (M.blade.map (PlusSt.galois p g)).map (glance d 1) :=
    Matrix.ext fun _ _ => galois_glance g _
  rw [h, ← send_const (glance d 1), ← Matrix.map_mul, r]; rfl

variable [Theta][Divisors]

def wheel (h : Calm p d) (j : Stroke p) : Change I (Bath p d) where
  val := M.spokes d j
  inv := brush j (axleKey h) ^ k • M.rims d j
  val_inv := by
    rw [mul_smul_comm, outer, smul_smul, ← mul_pow, ← _root_.map_mul, key_spoke,
      _root_.map_one, one_pow, one_smul]
  inv_val := by
    rw [smul_mul_assoc, inner, smul_smul, ← mul_pow, ← _root_.map_mul, key_spoke,
      _root_.map_one, one_pow, one_smul]

lemma unit_spokes (h : Calm p d) (j) : IsUnit (M.spokes d j) := (M.wheel h j).isUnit

open Classical in
def reel : Reel p I where
  spin d j := if h : Calm p d then M.wheel h 1 * (M.wheel h j)⁻¹ else 1

lemma spin_eq (h : Calm p d) (j) :
    M.reel.spin d j = M.wheel h 1 * (M.wheel h j)⁻¹ :=
  dite_eq_left h

lemma spin_spokes (h : Calm p d) (j) :
    (M.reel.spin d j).val * M.spokes d j = M.spokes d 1 := by
  rw [spin_eq _ h]
  exact Units.inv_mul_cancel_right _ (M.wheel h j)

lemma spin_inv_spokes (h : Calm p d) (j) :
    (M.reel.spin d j)⁻¹.val * M.spokes d 1 = M.spokes d j := by
  rw [← M.spin_spokes h j, ← mul_assoc, Units.inv_mul, one_mul]

lemma spin_restrict [WittData](hj : Fleck j) (h : Calm p d) (g : Calm p e) (l : e ≤ d) :
    cross (pour l) (M.reel.spin d j) = M.reel.spin e j := by
  apply Units.ext
  change (M.reel.spin d j).val.map (pour l) = _
  apply (M.unit_spokes g j).mul_left_inj.mp
  rw [M.spin_spokes g, ← M.restrict hj l, ← Matrix.map_mul, M.spin_spokes h]
  exact M.restrict (one_mem_germ (fleck p)) l

lemma spin_across (hj : Fleck j) (h : Calm p d) (g : Calm p e)
    (l : Region.Fits ((p : ℝ) ^ (1 : ℤ)) d.region e.region) :
    cross (B.phi p _ 1 l) (M.reel.spin d j) = M.reel.spin e j := by
  have unit : IsUnit (M.frob.map (algebraMap _ (Bath p e))) :=
    M.unit.map (algebraMap ℚ_[p] (Bath p e)).mapMatrix
  apply Units.ext
  change (M.reel.spin d j).val.map (B.phi p _ 1 l) = _
  apply (M.unit_spokes g j).mul_left_inj.mp
  apply unit.mul_left_inj.mp
  rw [M.spin_spokes g, mul_assoc, ← M.across hj l, ← Matrix.map_mul, M.spin_spokes h]
  exact M.across (one_mem_germ (fleck p)) l

end Mill

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Axle
