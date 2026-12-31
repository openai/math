module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Refrain
public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.LatticeData.Drift

/-!
# Drift identity
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
@[expose] public section

open ED Division

variable {d : Type} {C : Type} [CommRing C]

variable [Division] [Fintype d]
variable {k : Type} [Field k] [Algebra K0 k] [Algebra k C]
variable {p : Framed k d C} {r : Framed.Route d C} {D : Dial} {z : C}
variable [Laws]

open Trop System

variable {L : Type*} [Lattice L] [Nonempty L]
variable {w : LatticeData k C L} {A : Width d → L}

namespace Dial.rel

lemma exact_route (h : D.rel p z r) (ha : p.Accurate w A) (l W) :
    w.Exact (refrain p r l) (A W)
      (w.perm (Framed.walk r W (l.map rationalRow))⁻¹ (A (W + advance (l.map rationalRow)))) := by
  rw [h.refrain_eq l W, mul_comm]
  exact (ha.path W _).mul (w.exact_single ..)

lemma tight (h : D.rel p z r) (ha : p.Accurate w A)
    (f : Script (d → ℚ)) (u : Cˣ) :
    w.Tight (refrain p r f.plus) (A 0) ∧
    w.Tight (refrain p r f.minus * single k u) (A 0) :=
  ⟨(h.exact_route ha _ _).tight, ((h.exact_route ha _ _).mul (w.exact_single ..)).tight⟩

lemma travel (h : D.rel p z r) (ha : p.Accurate w A)
    (f : Script (d → ℚ)) (u : Cˣ) :
    w.δ (A f.width) (w.perm (f.jump r * u) (A 0)) =
    w.δ (w.act (refrain p r f.plus) (A 0)) (w.act (refrain p r f.minus * single k u) (A 0)) := by
  have e := h.exact_route ha f.plus 0
  have e' := (h.exact_route ha f.minus 0).mul (w.exact_single u _)
  rw [zero_add] at e
  rw [← e.patch e']
  symm
  have g := (h.exact_route ha f.minus f.width).mul (w.exact_single (f.jump r)⁻¹ _)
  have j : (f.jump r)⁻¹ * (Framed.walk r f.width (f.minus.map rationalRow))⁻¹ =
      (Framed.walk r 0 (f.plus.map rationalRow))⁻¹ := by
        rw [mul_comm, ← mul_inv_rev, Script.jump, div_mul_cancel]
  rw [f.meet, ← w.perm_mul, j] at g
  apply g.preserve
  have g' := w.exact_single (f.jump r * u)⁻¹ (w.perm (f.jump r * u) (A 0))
  rw [← w.perm_mul, inv_mul_cancel, w.perm_one] at g'
  have g'' := g'.mul e'
  rw [mul_left_comm, ← single_mul, mul_inv_rev, mul_comm _ (f.jump r)⁻¹,
      inv_mul_cancel_right] at g''
  exact g''

lemma drift_eq (h : D.rel p z r) (ha : p.Accurate w A)
    (f : Script (d → ℚ)) (u : Cˣ) (m : ℕ) :
    w.drift (refrain p r f.plus) (refrain p r f.minus * single k u) (A 0) m =
    w.δ (A (f.repeats m).width) (w.perm ((f.repeats m).jump r * u ^ m) (A 0)) := by
  rw [h.travel ha]
  simp only [Script.repeats, refrain_repeatList, single_pow, LatticeData.drift, mul_pow]

end Dial.rel
end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
