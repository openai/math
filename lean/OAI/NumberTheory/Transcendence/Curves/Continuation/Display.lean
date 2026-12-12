module

public import OAI.NumberTheory.Transcendence.Curves.Continuation.Spec
public import OAI.NumberTheory.Transcendence.MatrixApprox.Route
import OAI.NumberTheory.Transcendence.Shared.AnalyticMatrix

/-!
# Constructing systems in varying coordinates

Convenient constructors for analytic continuation systems: chart the
slots (fixed register) by varying finite alphabets (e.g. fibres of a
cover); in these coordinates the transport may be simpler, e.g. given
by wreath product matrices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Continuation

open Matrix MatrixApprox
open scoped Kronecker

variable {A : Finset ℂ}

/-- A changeable display. -/
structure Display (ι : U A → Type*) (S : Type*) [∀ x, Fintype (ι x)] [Fintype S] where
  chart (x) : Coord S (ι x) ℂ
  move {x y : U A} : πpath x y → Matrix (ι y) (ι x) ℂ

namespace Display

variable {ι : U A → Type*} {S : Type*} [∀ x, Fintype (ι x)] [Fintype S]
    (D : Display ι S)

abbrev write (x) := (D.chart x).mat
abbrev read (x) := (D.chart x).inv

def paint {x y : U A} (p : πpath x y) : Matrix S S ℂ :=
  (D.chart y).change (D.chart x) (D.move p)

lemma paint_write {x y : U A} (p : πpath x y) :
    D.paint p * D.write x = D.write y * D.move p :=
  Coord.change_mul_mat ..

lemma read_paint {x y : U A} (p : πpath x y) :
    D.read y * D.paint p = D.move p * D.read x := by
  classical
  rw [paint, Coord.change, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  simp [read]

variable {H H' : Type*} {x y : U A}

/-- Write selected columns. -/
def ins (r : H → ι x) : Matrix S H ℂ := (D.write x).submatrix id r

/-- Read selected rows. -/
def out (r : H → ι x) : Matrix H S ℂ := (D.read x).submatrix r id

lemma out_paint_ins (r : H → ι x) (r' : H' → ι y) (p : πpath x y) :
    D.out r' * D.paint p * D.ins r = (D.move p).submatrix r' r := by
  classical
  change (D.read y * D.paint p * D.write x).submatrix r' r = _
  rw [Matrix.mul_assoc, D.paint_write, ← Matrix.mul_assoc]
  simp [read, write]

/-- Taylor matrix of the selected columns. -/
def page (r : H → ι x) : Matrix S H (PowerSeries ℂ) :=
  .of fun i j => taylorSeries x fun z =>
    (D.write (toU _ z) * D.move (direct x (toU _ z))) i (r j)

/-- Taylor matrix of the selected rows. -/
def scan (r : H → ι x) : Matrix H S (PowerSeries ℂ) :=
  .of fun i j => taylorSeries x fun z =>
    (D.move (direct (toU _ z) x) * D.read (toU _ z)) (r i) j

variable [∀ x, DecidableEq (ι x)]

structure Sound : Prop where
  refl (x : U A) : D.move (.refl x) = 1
  trans {x y z : U A} (p : πpath x y) (q : πpath y z) :
    D.move (p.trans q) = D.move q * D.move p
  analytic (x : U A) (i j) : AnalyticAt ℂ (fun z =>
    (D.write (toU _ z) * D.move (direct x (toU _ z))) i j) (x : ℂ)

namespace Sound
variable {D} (h : D.Sound)
include h

lemma paint_trans {z} (p : πpath x y) (q : πpath y z) :
    D.paint (p.trans q) = D.paint q * D.paint p := by
  rw [paint, h.trans]
  exact Coord.change_mul ..

lemma paint_analytic (i j) :
    AnalyticAt ℂ (fun z => D.paint (direct x (toU _ z)) i j) (x : ℂ) :=
  analyticAt_matrix_mul _ (fun _ => D.read x)
    (h.analytic x) (fun _ _ => analyticAt_const) i j

variable [DecidableEq S]

lemma paint_refl (x : U A) : D.paint (.refl x) = 1 := by
  rw [paint, h.refl, Coord.change_one]

def iso (p : πpath x y) : GL S ℂ where
  val := D.paint p
  inv := D.paint p.symm
  val_inv := by rw [← h.paint_trans, Path.Homotopic.Quotient.symm_trans, h.paint_refl]
  inv_val := by rw [← h.paint_trans, Path.Homotopic.Quotient.trans_symm, h.paint_refl]

def system : System A S where
  T := D.paint
  refl := h.paint_refl
  trans := h.paint_trans
  analytic _ := h.paint_analytic
  analytic_rev x i j := by
    simp_rw [← direct_symm x]
    exact analyticAt_GL_inv (fun z => h.iso (direct x (toU _ z))) h.paint_analytic i j

lemma H_mul (r : H → ι x) :
    h.system.H x * (D.ins r).map PowerSeries.C = D.page r := by
  refine Matrix.ext fun i j => ?_
  symm
  rw [page, of_apply]
  simp_rw [← D.paint_write]
  simp only [Matrix.mul_apply, System.H, of_apply, map_apply]
  rw [taylorSeries_fun_sum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [taylorSeries_fun_mul (h.paint_analytic _ _) analyticAt_const, taylorSeries_const]
    rfl
  exact fun _ _ => (h.paint_analytic _ _).mul analyticAt_const

lemma mul_I (r : H → ι x) :
    (D.out r).map PowerSeries.C * h.system.I x = D.scan r := by
  refine Matrix.ext fun i j => ?_
  symm
  rw [scan, of_apply]
  simp_rw [← D.read_paint]
  simp only [Matrix.mul_apply, System.I, of_apply, map_apply]
  rw [taylorSeries_fun_sum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [taylorSeries_const_mul]
    rfl
  exact fun _ _ => analyticAt_const.mul (h.system.analytic_rev _ _ _)

/-- Full transfer in terms of the display. -/
lemma fullG (r : H → ι x) (r' : H' → ι y)
    (m t : ℕ) (z : ℕ → U A) (hx : z 0 = x) (hy : z t = y) :
    h.system.fullG m t z (D.ins r) (D.out r') =
      jetMat m (D.scan r') *
        ((1 : Matrix S S ℂ) ⊗ₖ tau m t (fun i => (z i : ℂ))) *
      jetMat (len m t) (D.page r) := by
  simp only [← h.H_mul, ← h.mul_I, jetMat_mul, jetMat_C, System.fullG,
    System.full, Matrix.mul_assoc, hx, hy]

lemma out_transfer_ins (r : H → ι x) (r' : H' → ι y)
    {x' y'} (p : πpath x' y') (hx : x' = x) (hy : y' = y) :
    D.out r' * h.system.T p * D.ins r =
      (D.move (p.cast hx.symm hy.symm)).submatrix r' r := by
  subst x' y'
  simpa [system] using D.out_paint_ins r r' p

end Sound
end Display

/-! ## Wreath product displays -/

structure Wreath (ι : U A → Type*) (S J : Type*) [∀ x, Fintype (ι x)] [Fintype S] where
  chart (x) : Coord S (ι x) ℂ
  act {x y : U A} : πpath x y → (ι x ≃ ι y)
  block {x y : U A} : πpath x y → ι x → Matrix J J ℂ

namespace Wreath

variable {ι : U A → Type*} {S J : Type*} [∀ x, Fintype (ι x)] [Fintype S]
    (W : Wreath ι S J) {x y : U A} [Fintype J] [DecidableEq J]

structure Sound : Prop where
  refl (x : U A) : W.act (.refl x) = .refl _
  trans {x y z : U A} (p : πpath x y) (q : πpath y z) :
    W.act (p.trans q) = (W.act p).trans (W.act q)
  refl_block (x : U A) (i) : W.block (.refl x) i = 1
  trans_block {x y z : U A} (p : πpath x y) (q : πpath y z) (i) :
    W.block (p.trans q) i = W.block q (W.act p i) * W.block p i
  analytic_chart (x : U A) (s i) : AnalyticAt ℂ (fun z =>
    (W.chart (toU _ z)).mat s (W.act (direct x (toU _ z)) i)) (x : ℂ)
  analytic_block (x : U A) (i a b) : AnalyticAt ℂ (fun z =>
    W.block (direct x (toU _ z)) i a b) (x : ℂ)
  analytic_chart_rev (x : U A) (i s) : AnalyticAt ℂ (fun z =>
    (W.chart (toU _ z)).inv (W.act (direct x (toU _ z)) i) s) (x : ℂ)
  analytic_block_rev (x : U A) (i a b) : AnalyticAt ℂ (fun z =>
    let p := direct x (toU _ z)
    W.block p.symm (W.act p i) a b) (x : ℂ)

lemma Sound.symm {W : Wreath ι S J} (h : W.Sound) (p : πpath x y) :
    W.act p.symm = (W.act p).symm := by
  ext i
  apply (W.act p).injective
  rw [Equiv.apply_symm_apply, ← Equiv.trans_apply, ← h.trans,
      Path.Homotopic.Quotient.symm_trans, h.refl]
  rfl

variable [∀ x, DecidableEq (ι x)]

def display : Display (fun x => ι x × J) (S × J) where
  chart x := (W.chart x).kronecker (.refl ℂ J)
  move p := (route (W.act p) (W.block p)).submatrix (Equiv.prodComm ..) (Equiv.prodComm ..)

omit [DecidableEq J] in
lemma move_apply (p : πpath x y) (i j) :
    W.display.move p i j =
      if i.1 = W.act p j.1 then W.block p j.1 i.2 j.2 else 0 :=
  rfl

lemma write_def (x : U A) : W.display.write x = (W.chart x).mat ⊗ₖ 1 := by
  simp [Display.write, display]

lemma read_def (x : U A) : W.display.read x = (W.chart x).inv ⊗ₖ 1 := by
  simp [Display.read, display]

lemma write_move_apply (p : πpath x y) (i j) :
    (W.display.write y * W.display.move p) i j =
      (W.chart y).mat i.1 (W.act p j.1) * W.block p j.1 i.2 j.2 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, write_def]
  simp [W.move_apply, one_apply]

lemma move_read_apply (p : πpath x y) (i j) :
    (W.display.move p * W.display.read x) i j =
      W.block p ((W.act p).symm i.1) i.2 j.2 * (W.chart x).inv ((W.act p).symm i.1) j.1 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, read_def]
  simp [W.move_apply, one_apply, ← Equiv.symm_apply_eq]

namespace Sound
variable {W} (h : W.Sound)
include h

lemma display : W.display.Sound where
  refl x := by
    simp only [Wreath.display, h.refl, Equiv.coe_refl]
    rw [show W.block (.refl x) = _ from funext (h.refl_block x)]
    rw [route_one, submatrix_one_equiv]
  trans p q := by
    simp only [Wreath.display]
    rw [submatrix_mul_equiv, route_mul, h.trans,
      show W.block (p.trans q) = _ from funext (h.trans_block p q)]
    rfl
  analytic x i j := by
    simp_rw [W.write_move_apply]
    exact (h.analytic_chart x _ _).mul (h.analytic_block x _ _ _)

variable {H : Type*} (r : H → ι x)

lemma page_eq (F : Matrix S H (PowerSeries ℂ)) (M : Matrix J J (PowerSeries ℂ))
    (hf : ∀ s i, taylorSeries x (fun z =>
      (W.chart (toU _ z)).mat s (W.act (direct x (toU _ z)) (r i))) = F s i)
    (hm : ∀ i a b, taylorSeries x (fun z =>
      W.block (direct x (toU _ z)) (r i) a b) = M a b) :
    W.display.page (Prod.map r id) = F ⊗ₖ M := by
  refine Matrix.ext fun i j => ?_
  simp only [Display.page, of_apply, W.write_move_apply, Prod.map_fst, Prod.map_snd, id_eq]
  rw [taylorSeries_fun_mul (h.analytic_chart _ _ _) (h.analytic_block _ _ _ _), hf, hm]
  rfl

lemma scan_eq (F : Matrix H S (PowerSeries ℂ)) (M : Matrix J J (PowerSeries ℂ))
    (hf : ∀ i s, taylorSeries x (fun z =>
      (W.chart (toU _ z)).inv (W.act (direct x (toU _ z)) (r i)) s) = F i s)
    (hm : ∀ i a b, taylorSeries x (fun z =>
      let p := direct x (toU _ z)
      W.block p.symm (W.act p (r i)) a b) = M a b) :
    W.display.scan (Prod.map r id) = F ⊗ₖ M := by
  refine Matrix.ext fun i j => ?_
  simp only [Display.scan, of_apply, W.move_read_apply, Prod.map_fst, Prod.map_snd, id_eq]
  simp_rw [← direct_symm x, h.symm, Equiv.symm_symm]
  rw [taylorSeries_fun_mul (h.analytic_block_rev _ _ _ _) (h.analytic_chart_rev _ _ _), hf,
      hm, mul_comm]
  rfl

end Sound

variable {a b : ℝ} {p : πpath x y}
omit [DecidableEq J]

lemma move_small (hb : ∀ i, MatSmall a (W.block p i)) :
    MatSmall a (W.display.move p) :=
  (MatSmall.route hb (W.act p)).submatrix _ _

lemma chart_small (h : (W.chart x).Small b) :
    (W.display.chart x).Small b := by
  change ((W.chart x).kronecker _).Small _
  rw [← add_zero b]
  exact h.kronecker (Coord.refl_small ..)

lemma paint_small (hb : ∀ i, MatSmall a (W.block p i))
    (hx : (W.chart x).Small b) (hy : (W.chart y).Small b) :
    MatSmall (b + a + Real.log (Fintype.card (ι y × J)) + b +
      Real.log (Fintype.card (ι x × J))) (W.display.paint p) :=
  (W.move_small hb).change (W.chart_small hy) (W.chart_small hx)

end Wreath

end OAI.NumberTheory.Transcendence.Curves.Continuation
