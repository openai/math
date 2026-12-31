module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Grid

/-!
# Pivot readings and their fiber charts

Given a block of pivot axes and scalar readings from a page, indexed by
those axes with matching colors, suppose they change in lockstep with those
page coordinates, when non-pivot coordinates are held fixed. Such a reading
is balanced, with explicit chart recording also the non-pivot coordinates.

Moreover the pivot readings can form a square reading by placing them in
those coordinates. Then its fibers are determined by the pivot readings,
and fibers of its complement by the non-pivot coordinates. Its matrix is
the column readings times pivot projection. These facts facilitate a
horizontal interpretation of the pivot flag reading.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

variable {I J : Type}
open PageMatrix

namespace Pivot

variable (e : J ↪ I)

abbrev Other := {i // i ∉ Set.range e}

variable {X : I → Type}

/-- The remaining coordinates. -/
def rest (x : ∀ i, X i) : ∀ i : Other e, X i.1 := fun i => x i.1

lemma rest_eq {x y : ∀ i, X i} :
    rest e x = rest e y ↔ ∀ i, i ∉ Set.range e → x i = y i :=
  ⟨fun h i hi => congrFun h ⟨i, hi⟩, fun h => funext fun i => h i.1 i.2⟩

lemma ext {x y : ∀ i, X i} (h : ∀ j, x (e j) = y (e j))
    (h' : rest e x = rest e y) : x = y := by
  funext i
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hi
    exact h j
  · exact (rest_eq e).mp h' i hi

variable [∀ i, AddCommGroup (X i)]

lemma rest_surjective (z : ∀ i : Other e, X i.1) : ∃ x, rest e x = z := by
  classical
  refine ⟨fun i => if hi : i ∉ Set.range e then z ⟨i, hi⟩ else 0, ?_⟩
  funext i
  simp only [rest, dite_eq_left i.2]

/-- Readings change in lockstep with pivot coordinates. -/
def Slide (f : (∀ i, X i) → ∀ j, X (e j)) : Prop :=
  ∀ x y, rest e x = rest e y → ∀ j, f x j - f y j = x (e j) - y (e j)

section
variable [Fintype J] [DecidableEq I]

def fill (v : ∀ j, X (e j)) : ∀ i, X i := ∑ j, Pi.single (e j) (v j)

theorem fill_in (v : ∀ j, X (e j)) (j : J) :
    fill e v (e j) = v j := by
  rw [fill, Finset.sum_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp
  · exact fun k _ h => Pi.single_eq_of_ne (e.injective.ne h.symm) _

theorem fill_out (v : ∀ j, X (e j)) {i} (hi : i ∉ Set.range e) :
    fill e v i = 0 := by
  rw [fill, Finset.sum_apply]
  exact Finset.sum_eq_zero fun j _ =>
    Pi.single_eq_of_ne (fun h => hi ⟨_, h.symm⟩) _

end

variable {e} {f : (∀ i, X i) → ∀ j, X (e j)} [Fintype J]

theorem Slide.bijective (h : Slide e f) :
    Function.Bijective (fun x => (f x, rest e x)) := by
  classical
  constructor
  · intro x y hxy
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hxy
    refine ext e (fun j => ?_) h₂
    rw [← sub_eq_zero, ← h x y h₂, h₁, sub_self]
  · rintro ⟨v, z⟩
    obtain ⟨x, rfl⟩ := rest_surjective e z
    let y := fill e (v - f x) + x
    have h₂ : rest e y = rest e x := by
      refine (rest_eq e).mpr fun i hi => ?_
      simp [y, fill_out e _ hi]
    refine ⟨y, Prod.mk.injEq .. |>.mpr ⟨?_, h₂⟩⟩
    funext j
    have := h y x h₂ j
    simp only [y, Pi.add_apply, fill_in, Pi.sub_apply, add_sub_cancel_right] at this
    exact sub_left_inj.mp this

theorem Slide.diff [DecidableEq I] (h : Slide e f) (x y)
    (he : rest e x = rest e y) :
    x - fill e (f x) = y - fill e (f y) := by
  refine ext e (fun j => ?_) ((rest_eq e).mpr fun i hi => ?_)
  · rw [Pi.sub_apply, Pi.sub_apply, fill_in, fill_in]
    exact (sub_eq_sub_iff_sub_eq_sub.mpr (h x y he j).symm)
  · simp [fill_out e _ hi, (rest_eq e).mp he i hi]

end Pivot

variable {T : Type} {P : Spread} {U : UFrame T}
  (K : Kit P U) (s : I → Bool) (M : T → Type)

/-- Pivot reading packaged at all times and markers. -/
structure PivotPen (e : J ↪ I) where
  f (j : J) : K.Pen s M (s (e j))
  slide (t a) : Pivot.Slide e (fun x j => f j t a x)

namespace PivotPen

open SetTheory.Langlands

variable {K s M} {e : J ↪ I} (z : PivotPen K s M e)

def read (t : T) (a : M t) (x : K.Grid s t) (j : J) := z.f j t a x

variable [Fintype J]

theorem bijective (t a) :
    Function.Bijective (fun x => (z.read t a x, Pivot.rest e x)) :=
  (z.slide t a).bijective

variable [DecidableEq I]

def square : K.Square s M := K.printAt s e z.f

theorem square_apply (t a x) :
    z.square t a x = Pivot.fill e (z.read t a x) :=
  K.printAt_apply ..

theorem square_eq (t a x y) (h : z.read t a x = z.read t a y) :
    z.square t a x = z.square t a y := by
  rw [square_apply, square_apply, h]

theorem square_diff (t a x y) (h : Pivot.rest e x = Pivot.rest e y) :
    (1-z.square) t a x = (1-z.square) t a y := by
  rw [Post.sub_apply, Post.sub_apply, square_apply, square_apply]
  exact (z.slide t a).diff _ _ h

variable {R : Type} [Ring R] (p : Postal K M R)

/-- All the column readings as a matrix. -/
def cols : Matrix I J R :=
  Matrix.of fun i j => p.col s (z.f j) i ()

variable [DecidableEq J]

theorem cols_cell (j) :
    z.cols p * inc (R := R) (cell j) = p.col s (z.f j) := by
  ext; rw [mul_inc_cell]; rfl

theorem square_cols :
    p.square s z.square = z.cols p * prj (R := R) e :=
  p.square_printAt s e z.f (z.cols p) fun j => (z.cols_cell p j).symm

omit [DecidableEq J] [Fintype J] in
private theorem pivot_entry (k j) :
    p.col s (z.f j) (e k) () = p.col s (K.get s (e j)) (e k) () := by
  rw [p.col_apply, p.col_apply]
  refine p.ev_eq ⟨1, .of_forall fun t a =>
    (Few.const (z.f j t a 0)).congr fun x => ?_⟩
  simp only [Post.sub_apply, Post.mul_apply, Kit.put_apply, Kit.get_apply]
  have he : Pivot.rest e (Pi.single (e k) x : K.Grid s t) = Pivot.rest e (0 : K.Grid s t) := by
    refine (Pivot.rest_eq e).mpr fun i hi => ?_
    have hne : i ≠ e k := fun h => hi ⟨k, h.symm⟩
    rw [Pi.single_eq_of_ne hne]
    rfl
  have h := z.slide t a _ _ he j
  rw [Pi.zero_apply, sub_zero] at h
  rw [← h, sub_sub_cancel]

omit [Fintype J] in
theorem prj_cols [Fintype I] :
    prj (R := R) e * z.cols p = 1 := by
  rw [prj_mul]
  ext k j
  rw [Matrix.submatrix_apply, cols, Matrix.of_apply, id_eq, z.pivot_entry p,
    p.col_get, inc]
  simp [Matrix.one_apply]

end PivotPen

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
