module

public import OAI.NumberTheory.Langlands.LatticeModifications.LatticeModificationsGauge
public import OAI.NumberTheory.Langlands.LatticeModifications.LatticeModificationsStep

/-!
# The divided edge group

Paper 4. In the matrix presentation the elementary
matrix is a diagonal D multiplying by the tag on the first
block (up: its inverse). Thus a pair of changes of basis is
compatible when P D = D Q. For action on truncated rings we
use the divided equations, not just this conjugation.

We call the blocks high/low according to the powers of the
tag. Thus an "upper" coordinate goes from low to high; on an
up-step it has *lower* triangular position in matrix notation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Step
open Gauge (matrix)

variable {n : ℕ} {E R S : Type} [CommRing R] [CommRing S] (s : Step n E)

/-- High block in each factor. -/
def High (e : E) (i : Fin n) : Prop :=
  if s.down then e = s.factor ∧ i.val < s.rank
  else ¬ (e = s.factor ∧ i.val < s.rank)

instance (e : E) (i : Fin n) : Decidable (s.High e i) := Classical.propDecidable _

lemma high_rev (e : E) (i : Fin n) : s.rev.High e i ↔ ¬ s.High e i := by
  cases h : s.down <;> simp [High, h]

lemma factor_of_mixed {e i j} (h : s.High e i) (k : ¬ s.High e j) : e = s.factor := by
  by_contra ne
  cases d : s.down <;> simp [High, ne, d] at h k

/-- Contraction on the high block. -/
def shrink (t : R) : MatFamily n E R :=
  fun e => Matrix.diagonal fun i => if s.High e i then t else 1

lemma shrink_mul_shrink (t r : R) : s.shrink t * s.shrink r = s.shrink (t * r) := by
  funext e
  rw [Pi.mul_apply]
  simp only [shrink, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  split <;> simp

@[simp] lemma shrink_one : s.shrink (1 : R) = 1 := by
  funext e
  simp [shrink]

lemma map_shrink (f : R →+* S) (t : R) :
    MatFamily.map f (s.shrink t) = s.shrink (f t) := by
  ext e i j
  simp [shrink, MatFamily.map_apply, RingHom.mapMatrix_apply, Matrix.diagonal_apply,
    apply_ite f]

lemma shrink_mul_shrink_rev (t : R) :
    s.shrink t * s.rev.shrink t = t • (1 : MatFamily n E R) := by
  ext e i j
  simp only [Pi.mul_apply, shrink, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
    Pi.smul_apply, Pi.one_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    high_rev]
  split_ifs <;> simp

/-- Invertible contraction. -/
def shrinkUnit : Rˣ →* Gauge n E R where
  toFun t := Gauge.ofMatrix (s.shrink t.val) (s.shrink (t⁻¹).val)
    (by simp [shrink_mul_shrink])
    (by simp [shrink_mul_shrink])
  map_mul' t r := Gauge.matrix_injective <| by
    rw [map_mul]
    exact (s.shrink_mul_shrink _ _).symm
  map_one' := Gauge.matrix_injective <| by
    rw [map_one]
    exact s.shrink_one

lemma matrix_shrinkUnit (t : Rˣ) : matrix (s.shrinkUnit t) = s.shrink t.val := rfl

lemma map_shrinkUnit (f : R →+* S) (t : Rˣ) :
    Gauge.map f (s.shrinkUnit t) = s.shrinkUnit (Units.map f.toMonoidHom t) :=
  Gauge.matrix_injective (s.map_shrink f _)

/-- The elementary modification in adapted frames. -/
def diag (t : Rˣ) : Gauge n E R :=
  if s.down then s.shrinkUnit t else (s.rev.shrinkUnit t)⁻¹

lemma map_diag (f : R →+* S) (t : Rˣ) :
    Gauge.map f (s.diag t) = s.diag (Units.map f.toMonoidHom t) := by
  cases d : s.down <;> simp [diag, d, map_shrinkUnit]

lemma diag_rev (t : Rˣ) : s.rev.diag t = (s.diag t)⁻¹ := by
  cases d : s.down <;> simp [diag, d]

lemma matrix_diag [DecidableEq E] (t : Rˣ) (e : E) :
    matrix (s.diag t) e = Matrix.diagonal fun i =>
      if e = s.factor ∧ i.val < s.rank then
        (if s.down then t else t⁻¹).val else 1 := by
  cases d : s.down <;>
    simp [diag, d, ← map_inv, matrix_shrinkUnit, shrink, High]

/-- Compatibility across the edge, as two commutative squares. -/
def Across (t : R) (x y : MatFamily n E R) : Prop :=
  SemiconjBy (s.shrink t) y x ∧ SemiconjBy (s.rev.shrink t) x y

lemma across_iff_entries {t : R} {x y} :
    s.Across t x y ↔ ∀ e i j,
      (if s.High e i then t else 1) * y e i j =
        x e i j * (if s.High e j then t else 1) ∧
      (if s.High e i then 1 else t) * x e i j =
        y e i j * (if s.High e j then 1 else t) := by
  simp only [Across, SemiconjBy, funext_iff, ← Matrix.ext_iff,
    Pi.mul_apply, shrink, Matrix.diagonal_mul, Matrix.mul_diagonal, high_rev,
    ite_not, forall_and]

variable {s} {t : R}

lemma Across.map {x y} (h : s.Across t x y) (f : R →+* S) :
    s.Across (f t) (MatFamily.map f x) (MatFamily.map f y) := by
  constructor
  · rw [← map_shrink]
    exact h.1.map _
  · rw [← map_shrink]
    exact h.2.map _

lemma across_map_iff {x y} {f : R →+* S} (hf : Function.Injective f) :
    s.Across (f t) (MatFamily.map f x) (MatFamily.map f y) ↔ s.Across t x y := by
  simp only [Across, SemiconjBy, ← map_shrink, ← map_mul, (MatFamily.map_injective hf).eq_iff]

lemma across_rev {x y} : s.rev.Across t x y ↔ s.Across t y x := by
  simp only [Across, rev_rev, and_comm]

lemma across_iff_shrink (t : Rˣ) (x y : Gauge n E R) :
    s.Across t.val (matrix x) (matrix y) ↔ x * s.shrinkUnit t = s.shrinkUnit t * y := by
  rw [← Gauge.matrix_injective.eq_iff]
  simp only [map_mul, matrix_shrinkUnit]
  refine ⟨fun h => h.1.symm, fun h => ⟨h.symm, ?_⟩⟩
  unfold SemiconjBy
  have aux : s.shrink t.val * (s.rev.shrink t.val * matrix x) =
      s.shrink t.val * (matrix y * s.rev.shrink t.val) := by
    rw [← mul_assoc, ← mul_assoc _ (matrix y), ← h, mul_assoc (matrix x), shrink_mul_shrink_rev]
    simp
  replace aux := congrArg ((s.shrink (t⁻¹).val) * ·) aux
  simpa only [← mul_assoc, shrink_mul_shrink, Units.inv_mul, shrink_one, one_mul] using aux

lemma across_iff_diag (t : Rˣ) (x y : Gauge n E R) :
    s.Across t.val (matrix x) (matrix y) ↔ x * s.diag t = s.diag t * y := by
  unfold diag
  split
  · exact across_iff_shrink _ _ _
  rw [← across_rev, across_iff_shrink, eq_inv_mul_iff_mul_eq, ← mul_assoc,
    mul_inv_eq_iff_eq_mul]
  exact eq_comm

lemma across_iff_diag_map {x y : Gauge n E R} {f : R →+* S}
    (hf : Function.Injective f) {z : Sˣ} (hz : f t = z.val) :
    s.Across t (matrix x) (matrix y) ↔
      Gauge.map f x * s.diag z = s.diag z * Gauge.map f y := by
  rw [← across_iff_diag, ← hz, Gauge.matrix_map, Gauge.matrix_map, across_map_iff hf]

lemma inverse_semiconj {x y : Gauge n E R} {a}
    (h : SemiconjBy a (matrix x) (matrix y)) :
    SemiconjBy a (matrix x⁻¹) (matrix y⁻¹) := by
  replace h := congrArg (· * matrix x⁻¹) h
  rw [mul_assoc, Gauge.matrix_mul_matrix_inv, mul_one] at h
  show _ = matrix y⁻¹ * a
  conv_rhs => rw [h]
  rw [← mul_assoc, ← mul_assoc, Gauge.matrix_inv_mul_matrix, one_mul]

variable (s)

/-- Divided edge-change group. -/
def edge (t : R) : Subgroup (Gauge n E R × Gauge n E R) where
  carrier := {u | s.Across t (matrix u.1) (matrix u.2)}
  one_mem' := ⟨.one_right _, .one_right _⟩
  mul_mem' hu hv := ⟨hu.1.mul_right hv.1, hu.2.mul_right hv.2⟩
  inv_mem' hu := ⟨inverse_semiconj hu.1, inverse_semiconj hu.2⟩

abbrev Edge (t : R) := ↥(s.edge t)

namespace Edge

variable {s}

def src : s.Edge t →* Gauge n E R :=
  (MonoidHom.fst _ _).comp (s.edge t).subtype

def dst : s.Edge t →* Gauge n E R :=
  (MonoidHom.snd _ _).comp (s.edge t).subtype

lemma ext {u v : s.Edge t} (hl : src u = src v) (hr : dst u = dst v) : u = v :=
  Subtype.ext (Prod.ext hl hr)

lemma across (u : s.Edge t) : s.Across t (matrix (src u)) (matrix (dst u)) := u.property

def mk (x y : Gauge n E R) (h : s.Across t (matrix x) (matrix y)) : s.Edge t :=
  ⟨(x, y), h⟩

@[simp] lemma src_mk (x y : Gauge n E R) (h : s.Across t (matrix x) (matrix y)) :
    src (mk x y h) = x := rfl

@[simp] lemma dst_mk (x y : Gauge n E R) (h : s.Across t (matrix x) (matrix y)) :
    dst (mk x y h) = y := rfl

def map (f : R →+* S) {t' : S} (h : f t = t') : s.Edge t →* s.Edge t' where
  toFun u := mk (Gauge.map f (src u)) (Gauge.map f (dst u))
    (by rw [Gauge.matrix_map, Gauge.matrix_map, ← h]; exact u.across.map f)
  map_mul' u v := ext (map_mul (Gauge.map f) (src u) (src v))
    (map_mul (Gauge.map f) (dst u) (dst v))
  map_one' := ext (map_one (Gauge.map f)) (map_one (Gauge.map f))

@[simp] lemma src_map (f : R →+* S) {t'} (h : f t = t') (u : s.Edge t) :
    src (map f h u) = Gauge.map f (src u) := rfl

@[simp] lemma dst_map (f : R →+* S) {t'} (h : f t = t') (u : s.Edge t) :
    dst (map f h u) = Gauge.map f (dst u) := rfl

end Edge
end OAI.NumberTheory.Langlands.LatticeModifications.Step
