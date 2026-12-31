module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Diamond
public import OAI.NumberTheory.Langlands.ED.Fiber
public import OAI.NumberTheory.Langlands.ED.FramedLaw
import OAI.NumberTheory.Langlands.ED.RowLaws

/-!
# Path action in actual geometric width fibers

In ordinary arithmetic: choosing line frames at the word point identifies
width-fiber basis elements with pairs (width, scalar unit). A `step` in
these coordinates is just multiplication by **one fixed basis element**,
the pivot (independent of source width); thus `Script.tau` means multiplication
by the signed product of pivots in the graded commutative monoid of fibers.

-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
@[expose] public section

open _root_.CategoryTheory AG QC Line Frame ED LineData Division

variable {d : Type} [Fintype d]
variable [Curve] [OriginData] [LineData]

namespace Screw

section graded
variable {A : CommAlgCat.{0} K0} {x : TE d A}

private lemma factor {m n : Fiber x} {s s' t t' : A}
    (hs : s • m = s' • n) (ht : t • m = t' • n) (a b : A) :
    (a*s + b*t) • m = (a*s'+b*t') • n := by
  rcases m with ⟨W, u⟩
  rcases n with ⟨V, v⟩
  have eq : W = V := congrArg Fiber.width hs
  subst V
  rw [Fiber.smul_mk, Fiber.smul_mk, add_smul, add_smul,
    mul_smul, mul_smul, mul_smul, mul_smul,
    Fiber.mk_injective W hs, Fiber.mk_injective W ht]

variable [FiberLaw]

/-- Unit graded element (basis of line) with given width and coordinate. -/
def stamp (b : ∀ W, (L W).Frame x) (z : Width d × Aˣ) : (Fiber x)ˣ :=
  (Fiber.isUnit_frame ((b z.1).scale z.2)).unit

lemma stamp_val (b : ∀ W, (L W).Frame x) (z : Width d × Aˣ) :
    (stamp b z).val = z.2.val • Fiber.mk z.1 (b z.1).vec := by
  rw [Fiber.smul_mk, ← vec_scale]; rfl

end graded

variable [Division] [Realize]
open scoped TensorProduct

section square
variable {A : CommAlgCat.{0} K0} {x : TE d A}
variable {W V X Y : Width d}

private lemma push (f : Arrow W X) (g : Arrow V Y)
    (m : (L W).sheaf.obj x) (n : (L V).sheaf.obj x) :
    Fiber.mk X ((realize f).app x m) * Fiber.mk Y ((realize g).app x n) =
    Fiber.mk _ ((realize (tensor f g)).app x
      ((mulIso W V).hom.app x (m ⊗ₜ n))) := by
  rw [Fiber.mul_mk_mk, realize_tensor]
  simp

variable [Laws]

private lemma slide (f : Arrow W X) (g : Arrow W Y)
    (e : X = Y) (h : symbol f = symbol g) (m : (L W).sheaf.obj x) :
    Fiber.mk X ((realize f).app x m) = Fiber.mk Y ((realize g).app x m) := by
  subst Y; rw [Laws.symbol_injective h]

private lemma exchange (row : d → GaussRat) (i)
    (m : (L W).sheaf.obj x) (n : (L V).sheaf.obj x) :
    Fiber.mk _ ((realize (sqArrow W row i)).app x m) * Fiber.mk V n =
      Fiber.mk W m * Fiber.mk _ ((realize (sqArrow V row i)).app x n) := by
  have e := (push (sqArrow W row i) (Division.id V) m n).trans
    ((slide _ _ (by abel) (by simp [Laws.symbol_tensor, Laws.symbol_id,
      symbol_sqArrow]) _).trans
      (push (Division.id W) (sqArrow V row i) m n).symm)
  simpa [realize_id] using e

end square

end Screw

open Screw

variable {k : Type} [Field k] [Algebra K0 k]
variable {C : Type} [CommRing C] [Algebra k C] {x : TE d (overK0 k C)}
variable [FiberLaw]

/-- Pivot of width twice the square of the row, in the graded fiber.
Stamp ratio definition to allow frames neither multiplicative nor
normalized at width zero. -/
def pivot (b : ∀ W, (L W).Frame x) (r : Framed.Route d C) (u : d → GaussRat) :
    (Fiber x)ˣ :=
  stamp b (step r u (0, 1)) / stamp b (0, 1)

variable [Division] [Division.Laws] [Realize]
variable {p : Framed k d C} {r : Framed.Route d C} {D : Dial} {z : C}
variable {b : ∀ W, (L W).Frame x}
variable (hb : p.Matches x b) (h : D.rel p z r)
include hb

local notation "A" => (overK0 k C)

local notation "ξ" => (@id (overK0 k C))

private lemma folded (W V : Width d) (u : d → GaussRat) (i) :
    ξ (p.eval (sqArrow W u i)) •
      (Fiber.mk _ (b (W + twice u)).vec * Fiber.mk _ (b V).vec) =
    ξ (p.eval (sqArrow V u i)) •
      (Fiber.mk _ (b W).vec * Fiber.mk _ (b (V + twice u)).vec) := by
  rw [← smul_mul_assoc, mul_comm (Fiber.mk W _), ← smul_mul_assoc, hb _, hb _,
    Fiber.smul_mk, Fiber.smul_mk, id_eq, id_eq, entry_smul_vec, entry_smul_vec,
    Screw.exchange, mul_comm]

include h

private lemma combined (W V : Width d) (u : d → GaussRat) :
    ξ (r W u).val •
      (Fiber.mk _ (b (W + twice u)).vec * Fiber.mk _ (b V).vec) =
    ξ (r V u).val •
      (Fiber.mk _ (b W).vec * Fiber.mk _ (b (V + twice u)).vec) := by
  let j := (algebraMap k C).comp (algebraMap K0 k)
  have g (W) : (r W u).val =
      (j D.a + j D.c * z) * p.eval (sqS W u) +
      (j D.b + j D.d * z) * p.eval (sqT W u) := by
    rw [h W u]
    dsimp only [j]
    ring
  rw [g W, g V]
  exact factor (folded hb W V u _) (folded hb W V u _) _ _

set_option backward.isDefEq.respectTransparency.types false in
lemma step_stamp (u : d → GaussRat) (w : Width d × Cˣ) :
    stamp b (step r u w) = stamp b w * pivot b r u := by
  rw [pivot, ← mul_div_assoc, eq_div_iff_mul_eq']
  apply Units.ext
  simp only [Units.val_mul, stamp_val]
  rcases w with ⟨W, z⟩
  change ((ξ (r W u).val * ξ z.val) • Fiber.mk _ (b (W + twice u)).vec)
      * ((1 : A) • Fiber.mk _ (b 0).vec) =
    (ξ z.val • Fiber.mk _ (b W).vec) *
      ((ξ (r 0 u).val * 1) • Fiber.mk _ (b (0 + twice u)).vec)
  rw [one_smul, mul_one, smul_mul_assoc, mul_comm, mul_smul,
    combined hb h, smul_mul_assoc, mul_comm (Fiber.mk W _),
    ← smul_mul_assoc, mul_comm (_ • _)]

lemma path_stamp (l : List (d → GaussRat)) (w : Width d × Cˣ) :
    stamp b (path r l w) = stamp b w * (l.map (pivot b r)).prod := by
  induction l generalizing w with
  | nil => simp [path]
  | cons u l ih =>
    rw [path, Equiv.Perm.mul_apply, ih, step_stamp hb h, List.map_cons,
      List.prod_cons, mul_assoc]

/-- Graded-fiber formula for τ. -/
theorem tau_stamp (f : Script (d → ℚ)) (w : Width d × Cˣ) :
    stamp b (f.tau r w) = stamp b w *
      (((f.plus.map rationalRow).map (pivot b r)).prod /
        ((f.minus.map rationalRow).map (pivot b r)).prod) := by
  rw [← mul_div_assoc, eq_div_iff_mul_eq', ← path_stamp hb h, ← path_stamp hb h,
    Script.tau, Equiv.Perm.mul_apply]
  simp

omit hb h [Division] [Division.Laws] [Realize]

set_option backward.isDefEq.respectTransparency.types false in
/-- Step element lives at twice-row-square width. -/
lemma width_pivot (b : ∀ W, (L W).Frame x) (r : Framed.Route d C) (u) :
    (pivot b r u).val.width = twice u := by
  have h : stamp b (step r u (0, 1)) = pivot b r u * stamp b (0, 1) := by
    rw [pivot, div_mul_cancel]
  simpa [stamp_val, step] using congrArg (fun v => v.val.width) h.symm

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
