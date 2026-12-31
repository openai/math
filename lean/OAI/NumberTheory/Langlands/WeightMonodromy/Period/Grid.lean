module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Postal
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.OpMat
public import OAI.NumberTheory.Langlands.PageMatrix.ByCell

/-!
# Grid letters

On a grid of axes (`Kit.Grid`) color specifies which side on each axis,
hence a page letter is one word of each corresponding shape.

A column letter function (`Kit.Pen`) is a `Post` reading a scalar
from a page. Square ones read a page. Given `Postal`, such functions
determine column, respectively square, matrices. This file lets us
build them and calculate the matrices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open OpMat PageMatrix

variable {I J T : Type} {P : Spread} {U : UFrame T}
  (K : Kit P U) (s : I → Bool) (M : T → Type)

namespace Kit

abbrev Grid (t : T) := ∀ i, K.Cell (s i) t
abbrev Pen (b : Bool) := Post U M (K.Cell b) (K.Grid s)
abbrev Square := Post U M (K.Grid s) (K.Grid s)

variable {M} {b : Bool}

/-- Axis inclusion in post convention (project in labels). -/
def get (i : I) : K.Pen s M (s i) := .exact (fun _ _ x => x i) (by simp)

/-- Axis projection in post convention (single in labels). -/
def put [DecidableEq I] (i : I) : Post U M (K.Grid s) (K.Cell (s i)) :=
  .exact (fun _ _ x => Pi.single i x) (by simp [Pi.single_add])

@[simp] theorem get_apply (i) (t) (a : M t) (x) : K.get s i t a x = x i := rfl

@[simp] theorem put_apply [DecidableEq I] (i) (t) (a : M t) (x) :
    K.put s i t a x = Pi.single i x := rfl

/-- Read from a block of axes by summing one-axis stamps. -/
def block [Fintype J] (e : J ↪ I) (f : ∀ j, K.Stamp M b (s (e j))) : K.Pen s M b :=
  ∑ j, (K.get s (e j)).mul (f j)

set_option backward.isDefEq.respectTransparency.types false in
theorem block_apply [Fintype J] (e : J ↪ I) (f : ∀ j, K.Stamp M b (s (e j))) (t a x) :
    K.block s e f t a x = ∑ j, f j t a (x (e j)) := by simp [block]

/-- Build a square, putting the given readings on some axes (zero elsewhere). -/
def printAt [DecidableEq I] [Fintype J] (e : J ↪ I)
    (f : ∀ j, K.Pen s M (s (e j))) : K.Square s M :=
  ∑ j, (f j).mul (K.put s (e j))

set_option backward.isDefEq.respectTransparency.types false in
theorem printAt_apply [DecidableEq I] [Fintype J] (e : J ↪ I)
    (f : ∀ j, K.Pen s M (s (e j))) (t a x) :
    K.printAt s e f t a x = ∑ j, Pi.single (e j) (f j t a x) := by simp [printAt]

end Kit

namespace Postal

variable {K M} {R : Type} [Ring R] (p : Postal K M R) [DecidableEq I] {b : Bool}

/-- Matrix (column) of a scalar reading. -/
def col : K.Pen s M b →+ Matrix I Unit R where
  toFun f := Matrix.of fun i _ => p.ev ((K.put s i).mul f)
  map_zero' := by
    ext i _
    simp only [Matrix.of_apply, Matrix.zero_apply]
    exact map_zero (p.ev (b := b) (c := s i))
  map_add' f g := by ext; simp only [Matrix.of_apply, Matrix.add_apply]; rw [← map_add]; rfl

theorem col_apply (f : K.Pen s M b) (i j) :
    p.col s f i j = p.ev ((K.put s i).mul f) := rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem col_get (i) : p.col s (K.get s i) = inc (cell i) := by
  ext i' _
  simp only [col_apply, inc, Matrix.submatrix_apply, id_eq, cell_apply, Matrix.one_apply]
  split
  · subst i'
    rw [← p.ev_one (s i)]
    congr 1
    ext
    simp
  · next h =>
      rw [← map_zero (p.ev (b := s i) (c := s i'))]
      congr 1
      ext
      simp [Ne.symm h]

theorem col_mul {c} (f : K.Pen s M c) (g : K.Stamp M b c) :
    p.col s (f.mul g) = p.col s f * knob (p.ev g) := by
  ext
  rw [col_apply, mul_sc_apply, col_apply, ← p.ev_mul]
  rfl

/-- Matrix of a square reading. -/
def square : K.Square s M →+ Matrix I I R where
  toFun f := Matrix.of fun i j => p.col s (f.mul (K.get s j)) i ()
  map_zero' := by
    ext i j
    simp only [Matrix.of_apply, Matrix.zero_apply]
    have h : (0 : K.Square s M).mul (K.get s j) = 0 := by ext; rfl
    rw [h, map_zero, Matrix.zero_apply]
  map_add' f g := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply]
    rw [← Matrix.add_apply, ← map_add]
    rfl

theorem square_apply (f : K.Square s M) (i j) :
    p.square s f i j = p.col s (f.mul (K.get s j)) i () := rfl

theorem square_one : p.square s 1 = 1 := by
  ext i j
  change p.col s (K.get s j) i () = _
  rw [col_get]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem square_put (i) (f : K.Pen s M (s i)) :
    p.square s (f.mul (K.put s i)) = p.col s f * prj (R := R) (cell i) := by
  ext j k
  rw [square_apply]
  by_cases h : i = k
  · subst k
    have h' : (f.mul (K.put s i)).mul (K.get s i) = f := by
      ext
      simp
    rw [h']
    simp [Matrix.mul_apply, prj, Matrix.one_apply]
  · have h' : (f.mul (K.put s i)).mul (K.get s k) = 0 := by
      ext
      simp [Ne.symm h]
    rw [h', map_zero]
    simp [Matrix.mul_apply, prj, h]

variable [Fintype J]

theorem col_block (e : J ↪ I) (f : ∀ j, K.Stamp M b (s (e j))) :
    p.col s (K.block s e f) = inc (R := R) e * asCol (fun j => p.ev (f j)) := by
  classical
  rw [← sum_inc, Kit.block, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [col_mul, col_get]
  congr 1
  ext
  rw [prj_cell_mul, knob_apply, asCol_apply]

theorem square_printAt [DecidableEq J] (e : J ↪ I)
    (f : ∀ j, K.Pen s M (s (e j))) (x : Matrix I J R)
    (h : ∀ j, p.col s (f j) = x * inc (R := R) (cell j)) :
    p.square s (K.printAt s e f) = x * prj (R := R) e := by
  rw [Kit.printAt, map_sum]
  simp only [square_put, h, sum_prj]

end Postal

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
