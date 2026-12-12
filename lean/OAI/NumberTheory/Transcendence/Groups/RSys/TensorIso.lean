module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Coordinates

/-!
# Tensor isomorphisms in fiber coordinates

A concrete description. We prove agreement with the Mathlib monoidal categories
separately.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.RSys.Pred

open Matrix

variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable {D F : Type} [Field D] [Algebra D ℂ] [Field F] [Algebra F ℂ]

variable (p : Pred K I)
variable (d : Coordinates K I D) (c : Coordinates K I F)
variable (R : Type*) [CommRing R]

/-- Tensor isomorphism of fiber functors (for all objects satisfying `p`, and
with respect to all morphisms). Intended for tensor-closed predicates, so
that unit and tensor product objects are always available. -/
structure TensorIso [Algebra D R] [Algebra F R] where
  atObj : ∀ {n : Type} [DecidableEq n] [Fintype n] (X : RSys K I n), p X → GL n R
  unit : ∀ h, atObj (RSys.unit K I) h = 1
  tens : ∀ {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    (X : RSys K I n) (Y : RSys K I m) hX hY hXY,
    atObj (X.tens Y) hXY = glTens (atObj X hX, atObj Y hY)
  natural : ∀ {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    {X : RSys K I n} {Y : RSys K I m} {f}, X.IsHom Y f → ∀ hX hY,
    c.read R X Y f * (atObj X hX).val = (atObj Y hY).val * d.read R X Y f

/-- Tensor automorphism of the Betti fiber functor over `R`. -/
abbrev BettiAut [Algebra ℚ R] := p.TensorIso (.betti K I) (.betti K I) R

/-- Tensor isomorphism from the Betti fiber functor to the de Rham fiber functor. -/
abbrev ComparisonIso [Algebra ℚ R] [Algebra K R] :=
  p.TensorIso (.betti K I) (.deRham K I) R

namespace TensorIso

variable [Algebra D R] [Algebra F R]

/-- Identity. -/
def id : p.TensorIso c c R where
  atObj _ _ := 1
  unit _ := rfl
  tens _ _ _ _ _ := (map_one _).symm
  natural _ _ _ := by rw [Units.val_one, Units.val_one, Matrix.mul_one, Matrix.one_mul]

variable {p d c R}

lemma ext {g g' : p.TensorIso d c R}
    (h : ∀ {n : Type} [DecidableEq n] [Fintype n] (X : RSys K I n) hX,
      g.atObj X hX = g'.atObj X hX) : g = g' := by
  cases g; cases g'
  congr
  funext _ _ _ X hX
  exact h X hX

/-- Inverse tensor isomorphism. -/
def symm (g : p.TensorIso d c R) : p.TensorIso c d R where
  atObj X h := (g.atObj X h)⁻¹
  unit _ := by rw [g.unit, inv_one]
  tens X Y hX hY _ := by rw [g.tens X Y hX hY, ← map_inv]; rfl
  natural hf hX hY := by
    rw [gl_mul_inv_eq, Matrix.mul_assoc, g.natural hf hX hY,
      ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

variable {B : Type} [Field B] [Algebra B ℂ] [Algebra B R]
variable {b : Coordinates K I B}

/-- Composition. -/
def comp (g : p.TensorIso d c R) (f : p.TensorIso b d R) : p.TensorIso b c R where
  atObj X h := g.atObj X h * f.atObj X h
  unit _ := by rw [g.unit, f.unit, mul_one]
  tens X Y hX hY _ := by rw [g.tens X Y hX hY, f.tens X Y hX hY, ← map_mul]; rfl
  natural h hX hY := by
    rw [Units.val_mul, Units.val_mul, ← Matrix.mul_assoc, g.natural h hX hY,
      Matrix.mul_assoc, f.natural h hX hY, Matrix.mul_assoc]

variable {n : Type} [DecidableEq n] [Fintype n]
variable (g : p.TensorIso d c R) (f : p.TensorIso b d R)

@[simp]
lemma id_atObj (X : RSys K I n) (h : p X) : (id p c R).atObj X h = 1 := rfl

@[simp]
lemma symm_atObj (X : RSys K I n) (h : p X) :
    g.symm.atObj X h = (g.atObj X h)⁻¹ := rfl

@[simp]
lemma comp_atObj (X : RSys K I n) (h : p X) :
    (g.comp f).atObj X h = g.atObj X h * f.atObj X h := rfl

lemma comp_assoc {A : Type} [Field A] [Algebra A ℂ] [Algebra A R]
    {a : Coordinates K I A} (e : p.TensorIso a b R) :
    (g.comp f).comp e = g.comp (f.comp e) :=
  ext fun _ _ => mul_assoc ..

@[simp]
lemma id_comp : (id p c R).comp g = g := ext fun _ _ => one_mul _

@[simp]
lemma comp_id : g.comp (id p d R) = g := ext fun _ _ => mul_one _

@[simp]
lemma symm_comp : g.symm.comp g = id p d R := ext fun _ _ => inv_mul_cancel _

@[simp]
lemma comp_symm : g.comp g.symm = id p c R := ext fun _ _ => mul_inv_cancel _

instance : Group (p.TensorIso c c R) where
  one := id p c R
  mul := comp
  inv := symm
  mul_assoc x y z := comp_assoc x y z
  one_mul := id_comp
  mul_one := comp_id
  inv_mul_cancel := symm_comp

/-- Evaluation as group homomorphism. -/
def atObjHom (X : RSys K I n) (h : p X) : p.TensorIso c c R →* GL n R where
  toFun σ := σ.atObj X h
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Restriction to a subcategory. -/
def restrict {q : Pred K I} (h : q ≤ p) : q.TensorIso d c R where
  atObj X hx := g.atObj X (h _ _ _ _ hx)
  unit _ := g.unit _
  tens X Y _ _ _ := g.tens X Y _ _ _
  natural hf _ _ := g.natural hf _ _

@[simp]
lemma restrict_atObj {q : Pred K I} (h : q ≤ p) (X : RSys K I n) (hx : q X) :
    (g.restrict h).atObj X hx = g.atObj X (h _ _ _ _ hx) := rfl

variable {S : Type*} [CommRing S] [Algebra D S] [Algebra F S]

/-- Scalar extension for a pair of algebra maps with the same underlying map. -/
def mapPair (ψ : R →ₐ[D] S) (φ : R →ₐ[F] S) (e : ψ.toRingHom = φ.toRingHom) :
    p.TensorIso d c S where
  atObj X hx := GeneralLinearGroup.map φ.toRingHom (g.atObj X hx)
  unit _ := by rw [g.unit, map_one]
  tens X Y hx hy _ := by rw [g.tens X Y hx hy, map_glTens]
  natural {n m _ _ _ _ X Y f} hf hx hy := by
    have ha : (c.read R X Y f).map φ.toRingHom = c.read S X Y f := c.map_read R X Y f φ
    have hb : (d.read R X Y f).map φ.toRingHom = d.read S X Y f := by
      rw [← e]
      exact d.map_read R X Y f ψ
    change _ * (g.atObj X hx).val.map φ.toRingHom = (g.atObj Y hy).val.map φ.toRingHom * _
    rw [← ha, ← hb, ← Matrix.map_mul, ← Matrix.map_mul, g.natural hf hx hy]

variable [Algebra D F] [IsScalarTower D F R] [IsScalarTower D F S]

/-- Scalar extension. -/
def post (φ : R →ₐ[F] S) : p.TensorIso d c S :=
  g.mapPair (φ.restrictScalars D) φ rfl

@[simp]
lemma post_atObj (φ : R →ₐ[F] S) (X : RSys K I n) (hx : p X) :
    (g.post φ).atObj X hx = GeneralLinearGroup.map φ.toRingHom (g.atObj X hx) := rfl

@[simp]
lemma post_id : g.post (AlgHom.id F R) = g := rfl

lemma post_post {T : Type*} [CommRing T] [Algebra D T] [Algebra F T] [IsScalarTower D F T]
    (φ : R →ₐ[F] S) (χ : S →ₐ[F] T) :
    (g.post φ).post χ = g.post (χ.comp φ) := rfl

/-- Scalar extension on tensor automorphisms as a group homomorphism. -/
def postHom (φ : R →ₐ[F] S) : p.TensorIso c c R →* p.TensorIso c c S where
  toFun σ := σ.post φ
  map_one' := ext fun _ _ => map_one _
  map_mul' _ _ := ext fun _ _ => map_mul ..

lemma post_comp_aut (φ : R →ₐ[F] S) (σ : p.TensorIso d d R) :
    (g.comp σ).post φ = (g.post φ).comp (σ.post (φ.restrictScalars D)) :=
  ext fun _ _ => map_mul ..

end TensorIso

/-- Comparison to any fiber coordinates. -/
def coordinateComparison : p.TensorIso (.betti K I) c ℂ where
  atObj X _ := c.frame X
  unit _ := c.frame_unit
  tens X Y _ _ _ := c.frame_tens X Y
  natural hf _ _ := by rw [Coordinates.read_betti, matOver_self _ hf.rat, c.read_complex_comm hf]

/-- Complex comparison point. -/
def comparisonIso : p.ComparisonIso ℂ := p.coordinateComparison _

end OAI.NumberTheory.Transcendence.Groups.RSys.Pred
