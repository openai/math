module

public import OAI.NumberTheory.Langlands.Hyper.Grade
public import Mathlib.Algebra.Algebra.Hom

/-!
# Koszul signs and supercommutative ℤ-graded algebras
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

variable {k : Type} [Field k]

/-- The sign (-1)^i. -/
def sgn (k : Type) [Field k] (i : ℤ) := (-1 : k) ^ i

@[simp] lemma sgn_zero : sgn k 0 = 1 := zpow_zero _
@[simp] lemma sgn_one : sgn k 1 = -1 := zpow_one _

lemma sgn_add (i j) : sgn k (i+j) = sgn k i * sgn k j :=
  zpow_add₀ (neg_ne_zero.mpr one_ne_zero) ..

lemma sgn_mul (i j) : sgn k (i*j) = (sgn k i)^j := zpow_mul _ _ _

@[simp] lemma sgn_sq (i) : sgn k i * sgn k i = 1 := by
  rw [sgn, ← mul_zpow]
  simp

@[simp] lemma sgn_neg (i) : sgn k (-i) = sgn k i := by
  rw [← mul_one (sgn k (-i)), ← sgn_sq (k := k) i, ← mul_assoc, ← sgn_add,
    neg_add_cancel, sgn_zero, one_mul]

namespace Grade

variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (g : Grade k V)

@[simp] lemma sgn_sgn (i) (x : V) : sgn k i • sgn k i • x = x := by
  rw [← mul_smul,sgn_sq,one_smul]

/-- Scale by (-1)^i. -/
def bend (i : ℤ) : V →ₗ[k] V :=
  g.scale ((-1 : kˣ) ^ i)

/-- Parity. -/
abbrev par := g.bend 1


@[simp] lemma bend_zero : g.bend 0 = .id := by simp [bend]

lemma bend_add (i j) (x) : g.bend (i+j) x = g.bend i (g.bend j x) := by
  rw [bend,zpow_add,scale_mul]; rfl

lemma scale_bend (t : kˣ) (i) (x) :
    g.scale t (g.bend i x) = g.bend i (g.scale t x) := by
  rw [bend, ← scale_mul, ← scale_mul, mul_comm]

lemma bend_comm (i j) (x) : g.bend i (g.bend j x) = g.bend j (g.bend i x) :=
  g.scale_bend ..

variable {g} {h : Grade k W} {i : ℤ} {x : V}

lemma Homog.bend (hx : g.Homog i x) (n) : g.bend n x = sgn k (n*i) • x := by
  rw [Grade.bend,hx,sgn_mul,sgn]
  simp

lemma Homog.par (hx : g.Homog i x) : g.par x = sgn k i • x := by
  rw [hx.bend,one_mul]

variable (g)

@[simp] lemma bend_bend (j) (x : V) : g.bend j (g.bend j x) = x := by
  induction x using g.induction with
  | homog i x hx => rw [hx.bend,map_smul,hx.bend,sgn_sgn]
  | add _ _ hx hy => rw [map_add,map_add,hx,hy]

lemma degree_bend (j) : g.Degree g 0 (g.bend j) :=
  degree_zero_iff.mpr fun _ _ => g.scale_bend ..

variable {g} {f : V →ₗ[k] W}

lemma Degree.bend (hf : g.Degree h i f) (j) (x) :
    h.bend j (f x) = sgn k (j*i) • f (g.bend j x) := by
  rw [Grade.bend,Grade.bend,hf,sgn_mul,sgn]
  simp

lemma Degree.par (hf : g.Degree h i f) (x) :
    h.par (f x) = sgn k i • f (g.par x) := by rw [hf.bend,one_mul]

end Grade

variable {A : Type*} [Ring A] [Algebra k A]

/-- A supercommutative grading. -/
structure Signed (k : Type) [Field k] (A : Type*) [Ring A] [Algebra k A]
    extends Grade k A where
  homog_one : toGrade.Homog 0 1
  mult (t : kˣ) (x y : A) : scale t (x*y) = scale t x * scale t y
  comm {i x} (hx : toGrade.Homog i x) (y : A) : x*y = toGrade.bend i y * x

namespace Signed

variable (g : Signed k A) {i j : ℤ} {x y : A}

lemma homog_mul (hx : g.Homog i x) (hy : g.Homog j y) : g.Homog (i+j) (x*y) := by
  intro t
  rw [g.mult,hx,hy,smul_mul_assoc,mul_smul_comm,zpow_add₀ t.ne_zero,mul_smul]

lemma comm' (hx : g.Homog i x) (y) : y*x = x * g.bend i y := by
  rw [g.comm hx,Grade.bend_bend]

lemma comm_sgn (hx : g.Homog i x) (hy : g.Homog j y) :
    x*y = sgn k (i*j) • (y*x) := by
  rw [g.comm hx,hy.bend,smul_mul_assoc]

@[simp] lemma scale_one' (t) : g.scale t 1 = 1 := by
  rw [g.homog_one,zpow_zero,one_smul]

def spin (t : kˣ) : A →ₐ[k] A :=
  AlgHom.ofLinearMap _ (g.scale_one' t) (g.mult _)

lemma bend_mul (i) (x y) : g.bend i (x*y) = g.bend i x * g.bend i y :=
  g.mult _ _ _

lemma bend_one (i) : g.bend i 1 = 1 := g.scale_one' _

end Signed

end OAI.NumberTheory.Langlands.Hyper
