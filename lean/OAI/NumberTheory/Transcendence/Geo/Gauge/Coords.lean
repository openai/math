module

public import OAI.NumberTheory.Transcendence.Geo.Gauge.Defs
public import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix

/-! # Constructing gauges from coordinate matrices

The frames may include additional data besides a Betti basis. It is enough that

* For each Cell and degree, there exists a frame.
* The pull, shift and cross matrices intertwine for **all** choices of the frames.

`Gauge.Coords.gauge` packages the gauge, `gl_gauge` gives its matrix on every frame.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory Matrix Module
open scoped TensorProduct Kronecker

namespace OAI.NumberTheory.Transcendence

namespace Cell
variable {K : Type} [Field K] (s : K →+* ℂ)
variable {X Y : Cell (SchFT K)}
variable {i j k t : ℤ}
variable {m n p : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
  [DecidableEq p] [Fintype p]

abbrev BBasis (X : Cell (SchFT K)) (s : K →+* ℂ) (i : ℤ) (n : Type) :=
  Basis n ℚ (X.HB (Sp.pt s) ℚ i)

/-- Matrix of pullback in Betti coordinates. -/
abbrev pullMat (f : X ⟶ Y) (a : Y.BBasis s i m) (b : X.BBasis s i n) :
    Matrix n m ℂ :=
  LinearMap.toMatrixOver (algebraMap ℚ ℂ) a b (pullB (Sp.pt s) ℚ i f)

abbrev shiftMat (h : t+j=i) (a : (X.shift t).BBasis s i m) (b : X.BBasis s j n) :
    Matrix n m ℂ :=
  LinearMap.toMatrixOver (algebraMap ℚ ℂ) a b (X.shiftB (Sp.pt s) ℚ h).toLinearMap

abbrev crossMat (h : i+j=k) (a : X.BBasis s i m) (b : Y.BBasis s j n)
    (c : (X ⊗ Y).BBasis s k p) : Matrix p (m × n) ℂ :=
  LinearMap.toMatrixOver (algebraMap ℚ ℂ) (a.tensorProduct b) c
    (TensorProduct.lift (crossB (Sp.pt s) ℚ h))

omit [DecidableEq n] in
lemma pullMat_eq (f : X ⟶ Y) (a : Y.BBasis s i m) (b : X.BBasis s i n) :
    pullMat s f a b =
      LinearMap.toMatrix (a.baseChange ℂ) (b.baseChange ℂ) (pullC s i f) :=
  (LinearMap.toMatrix_bc ..).symm

omit [DecidableEq n] in
lemma shiftMat_eq (h : t+j=i) (a : (X.shift t).BBasis s i m) (b : X.BBasis s j n) :
    shiftMat s h a b =
      LinearMap.toMatrix (a.baseChange ℂ) (b.baseChange ℂ) (X.shiftC s h).toLinearMap :=
  (LinearMap.toMatrix_bc ..).symm

omit [DecidableEq p] in
lemma crossMat_eq (h : i+j=k) (a : X.BBasis s i m) (b : Y.BBasis s j n)
    (c : (X ⊗ Y).BBasis s k p) :
    crossMat s h a b c =
      LinearMap.toMatrix ((a.baseChange ℂ).tensorProduct (b.baseChange ℂ))
        (c.baseChange ℂ) (TensorProduct.lift (crossC s h)) :=
  (LinearMap.toMatrix_lift_bc ..).symm

lemma pullC_id (x : X.HC s i) : pullC s i (𝟙 X) x = x := by
  simp [pullC, pullB]

lemma pullC_comp {Z : Cell (SchFT K)} (f : X ⟶ Y) (g : Y ⟶ Z) (x : Z.HC s i) :
    pullC s i (f ≫ g) x = pullC s i f (pullC s i g x) := by
  unfold pullC pullB
  rw [pullS_comp, LinearMap.baseChange_comp, LinearMap.comp_apply]

lemma pullC_injective_of_iso (f : X ⟶ Y) [IsIso f] :
    Function.Injective (pullC s i f) :=
  Function.LeftInverse.injective (g := pullC s i (inv f)) fun x => by
    rw [← pullC_comp, IsIso.inv_hom_id, pullC_id]

lemma crossC_one_left (x : X.HC s i) :
    crossC s (zero_add i) (oneC s) x = pullC s i (λ_ X).hom x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul r x =>
    unfold crossC pullC oneC crossB pullB
    rw [LinearMap.baseChange₂_tmul, LinearMap.baseChange_tmul,
      one_mul, unitB_oneS, crossS_one_left]

lemma crossC_one_right (x : X.HC s i) :
    crossC s (add_zero i) x (oneC s) = pullC s i (ρ_ X).hom x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, LinearMap.add_apply, map_add, hx, hy]
  | tmul r x =>
    unfold crossC pullC oneC crossB pullB
    rw [LinearMap.baseChange₂_tmul, LinearMap.baseChange_tmul,
      mul_one, unitB_oneS, crossS_one_right]

end Cell

open Cell

variable {K : Type} [Field K] {s : K →+* ℂ}

namespace BaseGauge
variable (g : BaseGauge s)
variable {X Y : Cell (SchFT K)} {i j k t : ℤ}
variable {m n p : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
  [DecidableEq p] [Fintype p]

lemma pull_matrix (f : X ⟶ Y) (a : Y.BBasis s i m) (b : X.BBasis s i n) :
    pullMat s f a b * g.matrix _ _ a =
      g.matrix _ _ b * pullMat s f a b := by
  unfold matrix
  rw [pullMat_eq, LinearMap.toMatrix_square_iff]
  exact fun _ => (g.pull ..).symm

lemma shift_matrix (h : t+j=i) (a : (X.shift t).BBasis s i m) (b : X.BBasis s j n) :
    shiftMat s h a b * g.matrix _ _ a =
      g.matrix _ _ b * shiftMat s h a b := by
  unfold matrix
  rw [shiftMat_eq, LinearMap.toMatrix_square_iff]
  exact fun _ => (g.shift ..).symm

lemma cross_matrix (h : i+j=k) (a : X.BBasis s i m) (b : Y.BBasis s j n)
    (c : (X ⊗ Y).BBasis s k p) :
    crossMat s h a b c * (g.matrix _ _ a ⊗ₖ g.matrix _ _ b) =
      g.matrix _ _ c * crossMat s h a b c := by
  symm
  unfold matrix
  rw [crossMat_eq, LinearMap.toMatrix_bilinear_square_iff]
  exact g.cross h

end BaseGauge

namespace Gauge

open Groups

/-- Frame-indexed data specifying a gauge. -/
structure Coords (s : K →+* ℂ) where
  Frame : Cell (SchFT K) → ℤ → FI → Type*
  exists_frame (X i) : ∃ m, Nonempty (Frame X i m)
  b {X i m} : Frame X i m → X.BBasis s i m
  mat {X i m} : Frame X i m → GL m ℂ
  pull {X Y i m n} (f : X ⟶ Y) (x : Frame Y i m) (y : Frame X i n) :
    pullMat s f (b x) (b y) * (mat x).val =
      (mat y).val * pullMat s f (b x) (b y)
  shift {X i j t m n} (h : t+j=i)
      (x : Frame (X.shift t) i m) (y : Frame X j n) :
    shiftMat s h (b x) (b y) * (mat x).val =
      (mat y).val * shiftMat s h (b x) (b y)
  cross {X Y i j k m n p} (h : i+j=k)
      (x : Frame X i m) (y : Frame Y j n) (z : Frame (X ⊗ Y) k p) :
    crossMat s h (b x) (b y) (b z) * ((mat x).val ⊗ₖ (mat y).val) =
      (mat z).val * crossMat s h (b x) (b y) (b z)

namespace Coords

variable (C : Coords s)
variable {X Y : Cell (SchFT K)} {i j k t : ℤ} {m n p : FI}

def atFrame (x : C.Frame X i m) : X.HC s i ≃ₗ[ℂ] X.HC s i :=
  .ofGL ((C.b x).baseChange ℂ) ((C.b x).baseChange ℂ) (C.mat x)

lemma mat_val (x : C.Frame X i m) :
    (C.mat x).val =
      LinearMap.toMatrix ((C.b x).baseChange ℂ) ((C.b x).baseChange ℂ)
        (C.atFrame x).toLinearMap := by
  rw [← LinearEquiv.val_toGL, atFrame, LinearEquiv.toGL_ofGL]

set_option maxRecDepth 2000 in
lemma atFrame_pull (f : X ⟶ Y) (x : C.Frame Y i m) (y : C.Frame X i n) (v) :
    C.atFrame y (pullC s i f v) = pullC s i f (C.atFrame x v) := by
  have h := C.pull f x y
  rw [C.mat_val x, C.mat_val y, pullMat_eq, LinearMap.toMatrix_square_iff] at h
  exact (h v).symm

def lin (X : Cell (SchFT K)) (i : ℤ) : X.HC s i ≃ₗ[ℂ] X.HC s i :=
  C.atFrame (C.exists_frame X i).choose_spec.some

lemma lin_eq (x : C.Frame X i m) :
    C.lin X i = C.atFrame x := by
  refine LinearEquiv.ext fun v => ?_
  have e := C.atFrame_pull (𝟙 X) x (C.exists_frame X i).choose_spec.some v
  rw [pullC_id, pullC_id] at e
  exact e

lemma lin_pull (f : X ⟶ Y) (v) :
    C.lin X i (pullC s i f v) = pullC s i f (C.lin Y i v) :=
  C.atFrame_pull ..

set_option maxRecDepth 2000 in
lemma lin_shift (h : t+j=i) (v) :
    C.lin X j (X.shiftC s h v) = X.shiftC s h (C.lin (X.shift t) i v) := by
  let x := (C.exists_frame (X.shift t) i).choose_spec.some
  let y := (C.exists_frame X j).choose_spec.some
  have e := C.shift h x y
  rw [C.mat_val x, C.mat_val y, shiftMat_eq, LinearMap.toMatrix_square_iff] at e
  exact (e v).symm

set_option maxRecDepth 2000 in
lemma lin_cross (h : i+j=k) (v : X.HC s i) (w : Y.HC s j) :
    C.lin _ k (crossC s h v w) = crossC s h (C.lin _ i v) (C.lin _ j w) := by
  let x := (C.exists_frame X i).choose_spec.some
  let y := (C.exists_frame Y j).choose_spec.some
  let z := (C.exists_frame (X ⊗ Y) k).choose_spec.some
  have e := (C.cross h x y z).symm
  rw [C.mat_val x, C.mat_val y, C.mat_val z, crossMat_eq,
    LinearMap.toMatrix_bilinear_square_iff] at e
  exact e v w

lemma lin_unit : C.lin _ 0 (oneC s) = oneC s := by
  obtain ⟨x,hx⟩ := (C.lin _ 0).surjective (oneC s)
  apply pullC_injective_of_iso s (ρ_ _).hom
  have e := C.lin_cross (zero_add 0) (oneC s) x
  rw [hx, crossC_one_left, C.lin_pull, hx] at e
  rw [← crossC_one_right, ← e, ← crossC_one_left]
  exact crossC_one_right ..

/-- The gauge specified by these coordinate matrices. -/
def gauge : Gauge s where
  act X i := (C.lin X i).toLinearMap
  pull f _ := C.lin_pull f
  shift _ _ _ _ := C.lin_shift
  cross := C.lin_cross
  unit := C.lin_unit
  bijective X i := (C.lin X i).bijective

lemma gl_gauge (x : C.Frame X i m) :
    C.gauge.gl X i (C.b x) = C.mat x := by
  apply Units.ext
  rw [val_gl, C.mat_val, ← C.lin_eq x]
  rfl

end Coords

end Gauge

end OAI.NumberTheory.Transcendence
