module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Canvas
public import OAI.NumberTheory.Langlands.PageMatrix.Block

/-!
# Three-gate probe recipes on the passive page

A stamp matrix, then application of paint matrices independently on
sides and tags (adding along tags), then another stamp matrix. The probe
itself is the graph of this composition. This file operates in a
coefficient ring (not assumed commutative).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Canvas

open PageMatrix

variable (C : Canvas) {R : Type*} [Semiring R]

/-- Tagged paint gate. Entrywise, applies `G b k` by left multiplication
on input matrices (`Axis` is column then row), and sums over `k`. -/
def varnish (G : Bool → C.Tags → Matrix (Fin C.d) (Fin C.d) R) :
    Matrix C.Out C.Work R :=
  Matrix.of fun (b, c, i) ((b', c', j), k) =>
    if b = b' ∧ c = c' then G b k i j else 0

lemma varnish_apply (G : Bool → C.Tags → Matrix (Fin C.d) (Fin C.d) R)
    (b c i b' c' j k) :
    C.varnish G (b, c, i) ((b', c', j), k) =
      if b = b' ∧ c = c' then G b k i j else 0 := rfl

/-- The whole probe transformation. -/
def recipe (f : Matrix C.Work C.Tags R)
    (G : Bool → C.Tags → Matrix (Fin C.d) (Fin C.d) R)
    (h : Matrix C.Out C.Out R) : Matrix C.Out C.Tags R :=
  h * C.varnish G * f

/-- The probe column (before selecting a tag). -/
def flagCol (M : Matrix C.Out C.Tags R) : Matrix C.I C.Tags R :=
  inc C.tag + inc C.dst * M

/-- Unit column at slot `k`. -/
def button (k : C.Tags) : Matrix C.Tags Unit R :=
  Matrix.of fun j _ => if j = k then 1 else 0

@[simp] lemma button_apply (k j : C.Tags) (x) :
    C.button (R := R) k j x = if j = k then 1 else 0 := rfl

@[simp] lemma mul_button {α : Type*} (M : Matrix α C.Tags R) (k : C.Tags) (a x) :
    (M * C.button (R := R) k) a x = M a k := by
  simp [Matrix.mul_apply]

lemma prj_flagCol (M : Matrix C.Out C.Tags R) : prj (R := R) C.tag * C.flagCol M = 1 := by
  have ap : Apart C.tag C.dst := fun _ _ => nofun
  rw [flagCol, Matrix.mul_add, prj_inc, ← Matrix.mul_assoc, ap.prj_inc, Matrix.zero_mul,
    add_zero]

lemma varnish_mul_apply (G : Bool → C.Tags → Matrix (Fin C.d) (Fin C.d) R)
    {α : Type*} (x : Matrix C.Work α R) (b c i a) :
    (C.varnish G * x) (b, c, i) a = ∑ k, ∑ j, G b k i j * x ((b, c, j), k) a := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun k _ => ?_
  cases b <;> simp [Fintype.sum_prod_type, varnish_apply]

variable {R' : Type*} [Semiring R'] (e : R →+* R')

lemma map_varnish (G : Bool → C.Tags → Matrix (Fin C.d) (Fin C.d) R) :
    (C.varnish G).map e = C.varnish fun b k => (G b k).map e := by
  refine Matrix.ext fun (b,c,i) ((b',c',j),k) => ?_
  simp [varnish_apply, apply_ite e]

lemma map_recipe (f : Matrix C.Work C.Tags R)
    (G : Bool → C.Tags → Matrix (Fin C.d) (Fin C.d) R)
    (h : Matrix C.Out C.Out R) :
    (C.recipe f G h).map e =
      C.recipe (f.map e) (fun b k => (G b k).map e) (h.map e) := by
  rw [recipe, Matrix.map_mul, Matrix.map_mul, map_varnish, recipe]

lemma map_flagCol (M : Matrix C.Out C.Tags R) :
    (C.flagCol M).map e = C.flagCol (M.map e) := by
  rw [flagCol, Matrix.map_add, Matrix.map_mul, map_inc, map_inc, flagCol]
  exact map_add e

lemma map_button (k : C.Tags) :
    (C.button k).map e = C.button k := by
  ext
  simp [apply_ite e]

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.Canvas
