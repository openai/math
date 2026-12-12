module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Hom
public import OAI.NumberTheory.Transcendence.Groups.RSys.MatOver
public import OAI.NumberTheory.Transcendence.Groups.RSys.Reindex

/-!
# Fiber coordinates

An auxiliary structure for stating results uniformly on either the Betti
or de Rham side. We record the matrix (`frame`) going from Betti to the new
coordinates, compatible with tensor constructions; moreover we require that
morphisms are rational in the new coordinates (over a given field).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

open Matrix Function
open scoped Kronecker

variable (K : IntermediateField ℚ ℂ) (I : Type*)
variable (F : Type) [Field F] [Algebra F ℂ]

/-- Tensor-compatible fiber coordinates. -/
structure Coordinates where
  frame : ∀ {n : Type} [DecidableEq n] [Fintype n], RSys K I n → GL n ℂ
  frame_unit : frame (unit K I) = 1
  frame_sum : ∀ {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    (X : RSys K I n) (Y : RSys K I m), frame (X.sum Y) = glSum (frame X, frame Y)
  frame_tens : ∀ {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    (X : RSys K I n) (Y : RSys K I m), frame (X.tens Y) = glTens (frame X, frame Y)
  frame_dual : ∀ {n : Type} [DecidableEq n] [Fintype n] (X : RSys K I n),
    frame X.dual = glDual (frame X)
  frame_reindex : ∀ {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    (X : RSys K I n) (e : n ≃ m), frame (X.reindex e) = glReindex e (frame X)
  rat : ∀ {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    {X : RSys K I n} {Y : RSys K I m} {f}, X.IsHom Y f →
    IsRationalPoint F ((frame Y).val * f * (frame X)⁻¹.val)

namespace Coordinates

/-- The de Rham coordinates. -/
def deRham : Coordinates K I K where
  frame X := X.P
  frame_unit := rfl
  frame_sum _ _ := rfl
  frame_tens _ _ := rfl
  frame_dual _ := rfl
  frame_reindex _ _ := rfl
  rat h := h.rat_dR

/-- The Betti coordinates. -/
def betti : Coordinates K I ℚ where
  frame _ := 1
  frame_unit := rfl
  frame_sum _ _ := (map_one _).symm
  frame_tens _ _ := (map_one _).symm
  frame_dual _ := (map_one _).symm
  frame_reindex _ _ := (map_one _).symm
  rat h := by simpa using h.rat

variable {K I F} (c : Coordinates K I F)
variable (R : Type*) [CommRing R]
variable {n m l s : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  [DecidableEq l] [Fintype l] [DecidableEq s] [Fintype s]
variable (X : RSys K I n) (Y : RSys K I m) (Z : RSys K I l) (W : RSys K I s)

@[simp]
lemma betti_frame : (betti K I).frame X = 1 := rfl

@[simp]
lemma deRham_frame : (deRham K I).frame X = X.P := rfl

lemma frame_eval (e : TensorExpr) : c.frame (X.eval e) = e.eval (c.frame X) := by
  induction e with
  | one => exact c.frame_unit
  | x => rfl
  | plus _ _ ih jh => rw [eval_plus, c.frame_sum, ih, jh]; rfl
  | tens _ _ ih jh => rw [eval_tens, c.frame_tens, ih, jh]; rfl
  | dual _ ih => rw [eval_dual, c.frame_dual, ih]; rfl

/-- Dummy system with P-matrix given by the frame. -/
def dummy : RSys K I n := ⟨c.frame X, X.T⟩

lemma dummy_unit : c.dummy (unit K I) = unit K I :=
  RSys.ext c.frame_unit rfl

lemma dummy_sum : c.dummy (X.sum Y) = (c.dummy X).sum (c.dummy Y) :=
  RSys.ext (c.frame_sum X Y) rfl

lemma dummy_tens : c.dummy (X.tens Y) = (c.dummy X).tens (c.dummy Y) :=
  RSys.ext (c.frame_tens X Y) rfl

lemma dummy_dual : c.dummy X.dual = (c.dummy X).dual :=
  RSys.ext (c.frame_dual X) rfl

lemma dummy_reindex (e : n ≃ m) : c.dummy (X.reindex e) = (c.dummy X).reindex e :=
  RSys.ext (c.frame_reindex X e) rfl

/-- Matrix in fiber coordinates, read over `R`. For intended use, the
argument is a morphism. -/
def read (c : Coordinates K I F) (R : Type*) [CommRing R] [Algebra F R]
    (X : RSys K I n) (Y : RSys K I m) (f : Matrix m n ℂ) : Matrix m n R :=
  matOver F R ((c.dummy X).dR (c.dummy Y) f)

@[simp]
lemma read_deRham [Algebra K R] (f : Matrix m n ℂ) :
    (deRham K I).read R X Y f = matOver K R (X.dR Y f) := rfl

@[simp]
lemma read_betti [Algebra ℚ R] (f : Matrix m n ℂ) :
    (betti K I).read R X Y f = matOver ℚ R f := by
  simp [read, dR, dummy]

variable [Algebra F R]

@[simp]
lemma read_add (f g : Matrix m n ℂ) :
    c.read R X Y (f + g) = c.read R X Y f + c.read R X Y g := by
  simp only [read, dR_add, map_add]

lemma read_qsmul [Algebra ℚ R] (q : ℚ) (f : Matrix m n ℂ) :
    c.read R X Y (q • f) = q • c.read R X Y f :=
  let φ : Matrix m n ℂ →+ Matrix m n R :=
    (matOver F R).toAddMonoidHom.comp
      ((c.dummy X).dREquiv (c.dummy Y)).toLinearMap.toAddMonoidHom
  map_rat_smul φ q f

@[simp]
lemma read_one : c.read R X X 1 = 1 := by rw [read, dR_one, matOver_one]

lemma read_reindex (e : n ≃ m) (h : X.reindex e = Y) :
    c.read R X Y (MatrixApprox.basisMap ℂ e) = MatrixApprox.basisMap R e := by
  rw [← h, read, dummy_reindex, dR_reindex, matOver_basisMap]

lemma read_dual (f : Matrix m n ℂ) :
    c.read R Y.dual X.dual fᵀ = (c.read R X Y f)ᵀ := by
  rw [read, dummy_dual, dummy_dual, dR_dual]
  rfl

lemma map_read {S : Type*} [CommRing S] [Algebra F S]
    (f : Matrix m n ℂ) (φ : R →ₐ[F] S) :
    (c.read R X Y f).map φ = c.read S X Y f :=
  map_matOver F φ _

variable {X Y} {f : Matrix m n ℂ}

lemma rat_dR (h : X.IsHom Y f) :
    IsRationalPoint F ((c.dummy X).dR (c.dummy Y) f) :=
  c.rat h

lemma read_complex (h : X.IsHom Y f) :
    c.read ℂ X Y f = (c.frame Y).val * f * (c.frame X)⁻¹.val :=
  matOver_self F (c.rat_dR h)

lemma read_complex_comm (h : X.IsHom Y f) :
    c.read ℂ X Y f * (c.frame X).val = (c.frame Y).val * f := by
  rw [read_complex c h, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]

lemma read_inj [Nontrivial R] {g : Matrix m n ℂ}
    (hf : X.IsHom Y f) (hg : X.IsHom Y g) :
    c.read R X Y f = c.read R X Y g ↔ f = g :=
  (matOver_inj F R (c.rat_dR hf) (c.rat_dR hg)).trans (dR_injective ..).eq_iff

lemma read_tens (h : X.IsHom Y f) (g : Matrix s l ℂ) :
    c.read R (X.tens Z) (Y.tens W) (f ⊗ₖ g) = c.read R X Y f ⊗ₖ c.read R Z W g := by
  rw [read, dummy_tens, dummy_tens, dR_tens]
  exact matOver_kronecker F R (c.rat_dR h)

lemma read_mul (h : X.IsHom Y f) (g : Matrix l m ℂ) :
    c.read R X Z (g * f) = c.read R Y Z g * c.read R X Y f := by
  rw [read, dR_mul _ (c.dummy Y)]
  exact matOver_mul' F R (c.rat_dR h)

lemma read_minj (h : X.IsHom Y f) (hi : Injective f.mulVec) :
    Injective (c.read R X Y f).mulVec :=
  matOver_minj F R (c.rat_dR h) ((minj_dR ..).mpr hi)

lemma read_msurj (h : X.IsHom Y f) (hs : Surjective f.mulVec) :
    Surjective (c.read R X Y f).mulVec :=
  matOver_msurj F R (c.rat_dR h) ((msurj_dR ..).mpr hs)

variable {Z}

lemma read_exact_of_minj {g : Matrix l m ℂ}
    (hf : X.IsHom Y f) (hg : Y.IsHom Z g)
    (hi : Injective f.mulVec) (he : Exact f.mulVec g.mulVec) :
    Exact (c.read R X Y f).mulVec (c.read R Y Z g).mulVec :=
  matOver_exact_of_minj F R (c.rat_dR hf) (c.rat_dR hg)
    ((minj_dR ..).mpr hi) ((exact_dR ..).mpr he)

end Coordinates
end OAI.NumberTheory.Transcendence.Groups.RSys
