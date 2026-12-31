module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TangentAPI
public import OAI.NumberTheory.Langlands.RankedGrade
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowSides
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank

/-!
# Mixed cylinder estimates

Paper 2, `fc:M:tensor` and variants.

Here `col` places a *generic* cut (via one specialization), `row` places an
*arbitrary* local cut from that window in the other factor. Then for the mixed gap
we have

```
   tangent(Y,Z) · gap(U,V)
 ≤ gap(col Y ⊓ row U, col Z ⊔ row V)
 ≤ gap(Y,Z) · gap(U,V) .
```

In particular exact value when Z ≤ Y, also for graded variants. A refined lower bound
replaces tangent by the comparison on some small duration, with an error controlled by the
small duration times product of ranks of the ambient bundles. And for a row coming from
specialized grades there is an identity with factor the generic rank difference.

All local gaps in evaluated length.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

theorem Subrank.gap_grCut_eq {L : Type*} [Lattice L] [IsModularLattice L] (r : Subrank L)
    {a b : L} (h : a ≤ b) (x y : L) :
    r.gap (grCut a b x) (grCut a b y) = r.gap (x ⊓ b) (y ⊔ a) := by
  trans r.gap (x ⊓ b) (grCut a b y)
  · rw [r.gap_eq, r.gap_eq, grCut, sup_assoc, sup_eq_right.mpr le_grCut]
  · rw [grCut_alt h, gap, gap, inf_comm (y ⊔ a), ← inf_assoc, inf_assoc x, inf_idem]

namespace ArithmeticIntersections.Arith

variable {R : Arith} {v : R.Place}

variable (s : Specialization v) (a b : ℝ) (C S : R.Bundle)
variable {W : R.C}

structure SpCylLaws (col : C.Cut → Sb W) (row : Sb (v.reduce a b S.obj) → Sb W) : Prop where
  isLocal : v.IsLocal W
  col_mono : Monotone col
  col_bot : col ⊥ = ⊥
  col_top : col ⊤ = ⊤
  row_mono : Monotone row
  row_bot : row ⊥ = ⊥
  row_top : row ⊤ = ⊤
  lower (e : v.Eval) (Y Z U V) :
    e.tanGap s C Y Z * e.gap U V ≤ e.gap (col Y ⊓ row U) (col Z ⊔ row V)
  upper (e : v.Eval) (Y Z U V) :
    e.gap (col Y ⊓ row U) (col Z ⊔ row V) ≤ gap Y Z * e.gap U V
  win (e : v.Eval) {d} (hd : 0 < d) (Y Z U V) :
    e.winGap s C d Y Z * e.gap U V - d * C.rank * S.rank ≤
      e.gap (col Y ⊓ row U) (col Z ⊔ row V)
  specialized (e : v.Eval) (Y Z) {U V : S.Cut} (le : V ≤ U) :
    e.gap (col Y ⊓ row (s.sp a b S U)) (col Z ⊔ row (s.sp a b S V)) =
      (rk U - rk V) * e.gap (s.sp a b C Y) (s.sp a b C Z)

namespace SpCylLaws

variable {s a b C S}
variable {col : C.Cut → Sb W} {row : Sb (v.reduce a b S.obj) → Sb W}
variable (h : SpCylLaws s a b C S col row) (e : v.Eval)
include h

theorem grade_row (Y Z) {U V} (hle : V ≤ U) :
    e.gap (grCut (row V) (row U) (col Y)) (grCut (row V) (row U) (col Z)) =
      e.gap (col Y ⊓ row U) (col Z ⊔ row V) :=
  (e.subrank h.isLocal).gap_grCut_eq (h.row_mono hle) ..

theorem grade_lower (Y Z) {U V} (hle : V ≤ U) :
    e.tanDist s C Y Z * e.gap U V ≤
      e.dx (grCut (row V) (row U) (col Y)) (grCut (row V) (row U) (col Z)) := by
  rw [Place.Eval.dx, h.grade_row e Y Z hle, h.grade_row e Z Y hle,
    Place.Eval.tanDist, add_mul]
  exact add_le_add (h.lower ..) (h.lower ..)

section
variable [TangentAPI] [s.Good]

theorem mixed_of_ge {Y Z} (hle : Z ≤ Y) (U V) :
    e.gap (col Y ⊓ row U) (col Z ⊔ row V) = (rk Y - rk Z) * e.gap U V := by
  apply le_antisymm
  · simpa only [gap, inf_eq_right.mpr hle] using h.upper e Y Z U V
  · rw [← e.tanGap_of_ge s C hle]
    exact h.lower ..

theorem len_inf (Y U) :
    e.len (col Y ⊓ row U).obj = rk Y * e.len U.obj := by
  have p := h.mixed_of_ge e (show ⊥ ≤ Y from bot_le) U ⊥
  simp only [h.col_bot, h.row_bot, sup_bot_eq] at p
  rw [← e.subrank_gap h.isLocal, ← e.subrank_gap (v.isLocal_reduce ..)] at p
  simpa [Subrank.gap, Sb.rk_bot] using! p

theorem gap_graded {Y Z} (hle : Z ≤ Y) (U V) :
    e.gap (grCut (col Z) (col Y) (row U)) (grCut (col Z) (col Y) (row V)) =
      (rk Y - rk Z) * e.gap U V := by
  rw [← e.subrank_gap h.isLocal, Subrank.gap_grCut_eq _ (h.col_mono hle), e.subrank_gap,
    inf_comm, sup_comm, h.mixed_of_ge e hle]

theorem gap_inf (Y U V) :
    e.gap (col Y ⊓ row U) (col Y ⊓ row V) = rk Y * e.gap U V := by
  simpa [grCut, h.col_bot, inf_comm, Sb.rk_bot] using
    h.gap_graded e (show ⊥ ≤ Y from bot_le) U V

theorem gap_sup (Y U V) :
    e.gap (col Y ⊔ row U) (col Y ⊔ row V) = (C.rank - rk Y) * e.gap U V := by
  simpa [grCut, h.col_top, sup_comm] using! h.gap_graded e (show Y ≤ ⊤ from le_top) U V

theorem gap_row (U V) :
    e.gap (row U) (row V) = C.rank * e.gap U V := by
  simpa [h.col_top] using! h.gap_inf e ⊤ U V

end
end SpCylLaws

open scoped Ac

/-- Specialization of generic left cylinder with the right factor reduced. -/
abbrev Specialization.spCol (Y : C.Cut) : Sb (C.obj ⊗ₒ v.reduce a b S.obj) :=
  s.spTensor a b C S ((tRight S.gen).sub Y)

structure SpCylFamily : Prop where
  col : SpCylLaws s a b C S (s.spCol a b C S) (tLeft C.obj).sub
  natural {a' b'} (T : R.Bundle) (g : Mor (v.reduce a b S.obj) (v.reduce a' b' T.obj))
      (Y U) :
    (C.obj ◁ₐ g).push (s.spCol a b C S Y ⊓ (tLeft C.obj).sub U) =
      s.spCol a' b' C T Y ⊓ (tLeft C.obj).sub (g.push U)
  left : SpCylLaws s a b C S (fun Y => v.lft a b C S (s.sp a b C Y)) (v.rgt a b C S)
  right : SpCylLaws s a b C S (fun Y => v.rgt a b S C (s.sp a b C Y)) (v.lft a b S C)

/-- Specialization-local part of `fc:M:tensor`, both orientations. -/
class SpCylAPI : Prop extends TangentAPI where
  family : ∀ {R : Arith} {v : R.Place} (s : Specialization v) [s.Good]
    (a b) (C S : R.Bundle), SpCylFamily s a b C S

end ArithmeticIntersections.Arith
end OAI.NumberTheory.Langlands
