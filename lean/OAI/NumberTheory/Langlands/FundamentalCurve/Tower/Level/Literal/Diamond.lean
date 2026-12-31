module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Script
import OAI.NumberTheory.Langlands.ED.RowLaws

/-!
# Script powers really are powers
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
@[expose] public section

open ED Division

variable {d : Type} {C : Type} [CommRing C]

open Equiv

/-- A step translates the width and multiplies by the pivot there. -/
def step (r : Framed.Route d C) (x : d → GaussRat) : Perm (Width d × Cˣ) where
  toFun z := (z.1 + twice x, r z.1 x * z.2)
  invFun z := (z.1 - twice x, (r (z.1 - twice x) x)⁻¹ * z.2)
  left_inv z := by simp
  right_inv z := by simp

def path (r : Framed.Route d C) : List (d → GaussRat) → Perm (Width d × Cˣ)
| [] => 1
| x :: l => path r l * step r x

def Script.tau (f : Script (d → ℚ)) (r : Framed.Route d C) : Perm (Width d × Cˣ) :=
  (path r (f.minus.map rationalRow))⁻¹ * path r (f.plus.map rationalRow)

lemma path_apply (r : Framed.Route d C) (l : List (d → GaussRat)) (W u) :
    path r l (W,u) = (W + advance l, Framed.walk r W l * u) := by
  induction l generalizing W u with
  | nil => simp [path, Framed.walk]
  | cons x l ih => simp [path, step, ih, Framed.walk, add_assoc, mul_assoc]

lemma path_append (r : Framed.Route d C) (l m) :
    path r (l ++ m) = path r m * path r l := by
  induction l with
  | nil => simp [path]
  | cons x l ih => rw [List.cons_append, path, path, ih, mul_assoc]

lemma path_repeatList (r : Framed.Route d C) (l m) :
    path r (repeatList l m) = path r l ^ m := by
  induction m with
  | zero => simp [path]
  | succ m ih => rw [repeatList_succ,path_append,ih,pow_succ]

lemma Script.tau_neg (f : Script (d → ℚ)) (r : Framed.Route d C) :
    f.neg.tau r = (f.tau r)⁻¹ := by simp [Script.neg, Script.tau]

lemma Script.tau_zero (f : Script (d → ℚ)) (r : Framed.Route d C) :
    f.tau r (0,1) = (f.width, f.jump r) := by
  unfold tau
  rw [Perm.mul_apply]
  apply (path r (f.minus.map rationalRow)).injective
  simp [path_apply, f.meet, Script.jump]

variable [Division] [Fintype d]
variable {k : Type} [Field k] [Algebra K0 k] [Algebra k C]
variable {p : Framed k d C} {r : Framed.Route d C} {D : Dial} {z : C}
variable [Laws]

lemma diamondArrow (x y : d → GaussRat) (W) (i j) :
    p.eval (sqArrow W x i) * p.eval (sqArrow (W + twice x) y j) =
      p.eval (sqArrow W y j) * p.eval (sqArrow (W + twice y) x i) := by
  rw [← p.eval_comp, ← p.eval_comp]
  exact compare _ _ (add_right_comm ..) (by
    rw [Laws.symbol_comp, Laws.symbol_comp, symbol_sqArrow, symbol_sqArrow,
      symbol_sqArrow, symbol_sqArrow, mul_comm])
where
  compare {U V} (a : Arrow W U) (b : Arrow W V) (e : U = V)
      (s : symbol a = symbol b) : p.eval a = p.eval b := by subst e; rw [Laws.symbol_injective s]

omit [Laws] in
lemma slide (h : D.rel p z r) (y) {s t : C} {W V}
    (hs : s * p.eval (sqS W y) = p.eval (sqS V y) * t)
    (ht : s * p.eval (sqT W y) = p.eval (sqT V y) * t) :
    s * (r W y).val = (r V y).val * t := by
  rw [h W, h V]
  generalize (algebraMap k C).comp (algebraMap K0 k) = q
  linear_combination (q D.a + q D.c * z) * hs + (q D.b + q D.d * z) * ht

lemma diamondSlide (h : D.rel p z r) (x y : d → GaussRat) (W) (i) :
    p.eval (sqArrow W x i) * (r (W + twice x) y).val =
      (r W y).val * p.eval (sqArrow (W + twice y) x i) :=
  slide h y (diamondArrow ..) (diamondArrow ..)

lemma Dial.rel.diamond (h : D.rel p z r) (x y : d → GaussRat) (W) :
    r W x * r (W + twice x) y = r W y * r (W + twice y) x :=
  Units.ext (slide h y (diamondSlide h y x W _).symm (diamondSlide h y x W _).symm)

lemma Dial.rel.commute_step (h : D.rel p z r) (x y : d → GaussRat) :
    Commute (step r x) (step r y) := by
  apply Perm.ext
  rintro ⟨W,u⟩
  rw [Perm.mul_apply, Perm.mul_apply]
  refine Prod.ext (add_right_comm ..) ?_
  change r (W+twice y) x * (r W y * u) = r (W+twice x) y * (r W x * u)
  rw [← mul_assoc, ← mul_assoc, mul_comm _ (r W y), h.diamond, mul_comm (r W x)]

lemma Dial.rel.commute_path (h : D.rel p z r) (l n) :
    Commute (path r l) (path r n) := by
  induction n with
  | nil => exact Commute.one_right _
  | cons y n ih =>
    apply ih.mul_right
    clear ih
    induction l with
    | nil => exact Commute.one_left _
    | cons x l ih => exact ih.mul_left (h.commute_step x y)

lemma Dial.rel.tau_repeats (h : D.rel p z r) (f : Script (d → ℚ)) (m) :
    (f.repeats m).tau r = f.tau r ^ m := by
  simp only [Script.repeats, Script.tau, map_repeatList, path_repeatList]
  rw [(h.commute_path _ _).inv_left.mul_pow, inv_pow]

/-- Coefficients in the bound for nonnegative powers of τ are iterations;
for negative powers use this with `f.neg` and `Script.tau_neg`. -/
lemma Dial.rel.iterate (h : D.rel p z r) (f : Script (d → ℚ)) (m : ℕ) :
    (f.tau r ^ m) (0, 1) = (m • f.width, (f.repeats m).jump r) := by
  rw [← h.tau_repeats, Script.tau_zero, Script.width_repeats]

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
