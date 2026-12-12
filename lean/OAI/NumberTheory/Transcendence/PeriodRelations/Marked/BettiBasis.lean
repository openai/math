module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.FrameModels

/-!
# Betti frames in fibers

We record pull, shift and cross matrices (step functions of a complex
parameter), and their compatibility with fibers, including gauges there.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations

open AlgebraicGeometry CategoryTheory MonoidalCategory Module
open Cell Geo Matrix
open scoped Kronecker

variable {A B : Type} [CommRing A] [CommRing B]
variable {k : Type} [Field k] (s : k →+* ℂ)
variable {X Y : Cell (SchFT A)} {i j d : ℤ}
variable {m n p : Type}

namespace Marked.Fiber

abbrev tensor {t : A →+* B} (x : Fiber X t) (y : Fiber Y t) : Fiber (X ⊗ Y) t where
  cell := x.cell ⊗ y.cell
  π := x.π.prod y.π
  cart := x.cart.prod y.cart

abbrev shift {t : A →+* B} (x : Fiber X t) (d : ℤ) : Fiber (X.shift d) t where
  cell := x.cell.shift d
  π := x.π.shift d
  cart := x.cart.shift d

end Marked.Fiber

namespace Tame.BFrame
open Marked

variable {t : A →+* k}

def fiber (r : BFrame X i m) (x : Fiber X t) : x.cell.BBasis s i m :=
  (r.b _).map (x.cart.pullBEquiv ℚ i rfl)

lemma fiber_eq (r : BFrame X i m) (x : Fiber X t) {c : (Sp A).pt ℂ}
    (h : (Sp.map t).pt (Sp.pt s) = c) :
    r.fiber s x = (r.b c).map (x.cart.pullBEquiv ℚ i h) := by subst c; rfl

lemma fiber_apply (r : BFrame X i m) (x : Fiber X t) {c : (Sp A).pt ℂ}
    (h : (Sp.map t).pt (Sp.pt s) = c) (a : m) :
    r.fiber s x a = x.π.pullB ℚ i h (r.b c a) := by rw [fiber_eq _ _ _ h, Basis.map_apply]; rfl

lemma fiber_repr (r : BFrame X i m) (x : Fiber X t) {c : (Sp A).pt ℂ}
    (h : (Sp.map t).pt (Sp.pt s) = c) (u : X.HB c ℚ i) :
    (r.fiber s x).repr (x.π.pullB ℚ i h u) = (r.b c).repr u := by
  rw [fiber_eq _ _ _ h, ← x.cart.pullBEquiv_apply ℚ i h]
  simp

def pull (r : BFrame X i m) (q : BFrame Y i n)
    (f : X ⟶ Y) (c : (Sp A).pt ℂ) : Matrix m n ℂ :=
  Matrix.of fun a b => algebraMap ℚ ℂ ((r.b c).repr (pullB c ℚ i f (q.b c b)) a)

def shift (r : BFrame X j m) (q : BFrame (X.shift d) i n)
    (h : d+j=i) (c : (Sp A).pt ℂ) : Matrix m n ℂ :=
  Matrix.of fun a b => algebraMap ℚ ℂ ((r.b c).repr (X.shiftB c ℚ h (q.b c b)) a)

def cross (r : BFrame (X ⊗ Y) d p) (q : BFrame X i m) (q' : BFrame Y j n)
    (h : i+j=d) (c : (Sp A).pt ℂ) : Matrix p (m × n) ℂ :=
  Matrix.of fun a b =>
    algebraMap ℚ ℂ ((r.b c).repr (crossB c ℚ h (q.b c b.1) (q'.b c b.2)) a)

section

variable [Tameness] [QBase (Sp A)] [Finite m] [Finite n] [Finite p]

lemma pull_step (r : BFrame X i m) (q : BFrame Y i n) (f : X ⟶ Y) :
    Step (r.pull q f) :=
  Step.matrix fun a b =>
    (r.step_repr SA.self ((q.sect b).pull f)).map fun v => algebraMap ℚ ℂ (v a)

lemma shift_step (r : BFrame X j m) (q : BFrame (X.shift d) i n) (h : d+j=i) :
    Step (r.shift q h) :=
  Step.matrix fun a b =>
    (r.step_repr SA.self ((q.sect b).shift h)).map fun v => algebraMap ℚ ℂ (v a)

lemma cross_step (r : BFrame (X ⊗ Y) d p) (q : BFrame X i m) (q' : BFrame Y j n)
    (h : i+j=d) :
    Step (r.cross q q' h) :=
  Step.matrix fun a b =>
    (r.step_repr SA.self ((q.sect b.1).cross (q'.sect b.2) h)).map fun v =>
      algebraMap ℚ ℂ (v a)

end

variable (x : Fiber X t) (y : Fiber Y t)
variable [Fintype m] [Fintype n] [DecidableEq n]

lemma pull_fiber (r : BFrame X i m) (q : BFrame Y i n) (f : X ⟶ Y) :
    r.pull q f (Sp.pt (s.comp t)) =
      pullMat s (x.map y f) (q.fiber s y) (r.fiber s x) := by
  have e := hol_pt_comp (rfl : s.comp t = _)
  ext a b
  rw [pullMat, LinearMap.toMatrixOver_apply, fiber_apply _ _ _ e, (x.comm y f).pullB ℚ i e, fiber_repr]
  rfl

lemma shift_fiber (r : BFrame X j m) (q : BFrame (X.shift d) i n) (h : d+j=i) :
    r.shift q h (Sp.pt (s.comp t)) =
      shiftMat s h (q.fiber s (x.shift d)) (r.fiber s x) := by
  have e := hol_pt_comp (rfl : s.comp t = _)
  have nat (u) :
      x.cell.shiftB _ ℚ h ((x.shift d).π.pullB ℚ i e u) =
        x.π.pullB ℚ j e (X.shiftB _ ℚ h u) :=
    Along.shiftS_pullS ..
  ext a b
  rw [shiftMat, LinearMap.toMatrixOver_apply, fiber_apply _ _ _ e, LinearEquiv.coe_coe,
    nat, fiber_repr]
  rfl

variable [DecidableEq m] [Fintype p]

lemma cross_fiber (r : BFrame (X ⊗ Y) d p) (q : BFrame X i m) (q' : BFrame Y j n)
    (h : i+j=d) :
    r.cross q q' h (Sp.pt (s.comp t)) =
      crossMat s h (q.fiber s x) (q'.fiber s y) (r.fiber s (x.tensor y)) := by
  have e := hol_pt_comp (rfl : s.comp t = _)
  ext a b
  rw [crossMat, LinearMap.toMatrixOver_apply, Basis.tensorProduct_apply,
    TensorProduct.lift.tmul, fiber_apply _ _ _ e, fiber_apply _ _ _ e,
    ← Along.pullB_crossB]
  erw [r.fiber_repr s (x.tensor y) e]
  rfl

omit [Fintype m] in
lemma pull_id (r : BFrame X i m) (c : (Sp A).pt ℂ) :
    r.pull r (𝟙 X) c = 1 := by
  ext a b
  simp [pull, Matrix.one_apply, Finsupp.single_apply, eq_comm]

def gauge (r : BFrame X i m) (t : A →+* k) (g : Gauge s) : GL m ℂ :=
  g.gl _ i (r.fiber s (Fiber.std X t))

lemma gauge_fiber (r : BFrame X i m) (g : Gauge s) :
    r.gauge s t g = g.gl _ i (r.fiber s x) := by
  let z := Fiber.std X t
  have h := g.pull_matrix (z.map x (𝟙 X)) (r.fiber s x) (r.fiber s z)
  rw [← pull_fiber, pull_id, Matrix.one_mul, Matrix.mul_one] at h
  exact Units.ext h.symm

lemma pull_gauge (r : BFrame X i m) (q : BFrame Y i n) (f : X ⟶ Y) (g : Gauge s) :
    r.pull q f (Sp.pt (s.comp t)) * (q.gauge s t g).val =
      (r.gauge s t g).val * r.pull q f (Sp.pt (s.comp t)) := by
  rw [pull_fiber s (Fiber.std _ t) (Fiber.std _ t)]
  exact g.pull_matrix ..

lemma shift_gauge (r : BFrame X j m) (q : BFrame (X.shift d) i n) (h : d+j=i)
    (g : Gauge s) :
    r.shift q h (Sp.pt (s.comp t)) * (q.gauge s t g).val =
      (r.gauge s t g).val * r.shift q h (Sp.pt (s.comp t)) := by
  let x := Fiber.std X t
  rw [shift_fiber s x, gauge_fiber s (x.shift d)]
  exact g.shift_matrix ..

lemma cross_gauge [DecidableEq p] (r : BFrame (X ⊗ Y) d p)
    (q : BFrame X i m) (q' : BFrame Y j n) (h : i+j=d) (g : Gauge s) :
    r.cross q q' h (Sp.pt (s.comp t)) * ((q.gauge s t g).val ⊗ₖ (q'.gauge s t g).val) =
      (r.gauge s t g).val * r.cross q q' h (Sp.pt (s.comp t)) := by
  let x := Fiber.std X t
  let y := Fiber.std Y t
  rw [cross_fiber s x y, gauge_fiber s (x.tensor y)]
  exact g.cross_matrix ..

/-! ## Compatibility with base change -/

omit [Fintype m] [DecidableEq m] in
lemma fiber_comp' {l : Type} [Field l] {s' : l →+* ℂ} {u : k →+* l}
    (h : s'.comp u = s) (z : Fiber x.cell u)
    (v : A →+* l) (e : u.comp t = v) (r : BFrame X i m) (a : m) :
    r.fiber s' (x.comp' z v e) a =
      z.π.pullB ℚ i (hol_pt_comp h) (r.fiber s x a) := by
  have e' := Fiber.square u t e
  rw [fiber_apply _ _ _ (Along.pt_comp' (hol_pt_comp h) rfl e'), fiber_apply s _ _ rfl]
  exact Along.pullB_comp' ℚ i (hol_pt_comp h) rfl _ e' ..

variable [QBase (Sp B)]

omit [Fintype m] [DecidableEq m] in
lemma restrict_fiber (r : BFrame X i m)
    {u : A →+* B} (w : Fiber X u) {v : B →+* k} (z : Fiber w.cell v) :
    (r.restrict w.cart).fiber s z = r.fiber s (w.comp z) := by
  ext a
  have e := Fiber.square v u rfl
  rw [fiber_apply _ _ _ rfl, restrict_apply _ _ rfl, fiber_apply _ _ _ (Along.pt_comp' rfl rfl e)]
  exact (Along.pullB_comp' ℚ i rfl rfl _ e ..).symm

omit [Fintype m] [DecidableEq m] in
lemma restrict_lift (r : BFrame X i m)
    {u : A →+* B} (w : Fiber X u) (v : B →+* k) (e : v.comp u = t) :
    (r.restrict w.cart).fiber s (w.lift x v e) = r.fiber s x := by
  subst t
  rw [restrict_fiber]
  apply eq_of_heq
  exact (show ∀ z₁ z₂ : Fiber X (v.comp u), z₁ = z₂ → HEq (r.fiber s z₁) (r.fiber s z₂) by
      rintro _ _ rfl; rfl) _ _ (w.comp'_lift ..)

lemma restrict_gauge (r : BFrame X i m)
    {u : A →+* B} (w : Fiber X u) (v : B →+* k) (g : Gauge s) :
    (r.restrict w.cart).gauge s v g = r.gauge s (v.comp u) g := by
  let z := Fiber.std w.cell v
  rw [gauge_fiber s z, gauge_fiber s (w.comp z), restrict_fiber]

end Tame.BFrame

end OAI.NumberTheory.Transcendence.PeriodRelations
