module

public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Detect.DetectFamily
public import OAI.NumberTheory.Langlands.Format
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Recognize
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Outgoing
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.MassBasic

/-!
# Quantitative estimate for detection

Compare a cost-controlled observation with the left box of a projective screen.
For f, g : A → B positive source and target, assume Vg factors through Vf where V
is the box observation. The restriction of g to the fiber of f then factors through
an object of cost bounded by the deficiency of Vf. Indeed the observed restriction
is zero; the fiber may have positive-degree tail, but at most the stated deficiency.
Apply the Pair outgoing factorization (B has low phases by recognition).

Thus if a is killed by f, the composite with g has rank bounded on any cost-controlled
observation.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency.Detect

open _root_.CategoryTheory
open Pair
open scoped Ac

variable {C : TriCat.{0}} {E : Ac.{0}} [Abel E] [Measured E]
variable {A B U : C}

private theorem fiber {V : AF C.ac E} (h : V.Cohom)
    (hA : Above V 0 A) (hB : Above V 0 B)
    {k : U ⟶ A} {f : A ⟶ B} (t : C.tri k f) :
    Above V (-1) U ∧
    len E (obs V U 1) = len E (V.sample B) - (len E).rk (V.onTri f) := by
  constructor
  · exact h.above (t.ext.rot' (C.shift_neg_one _))
      ((hB.shift _).mono (by norm_num)) (hA.mono (by norm_num))
  · obtain ⟨j, r⟩ := t.rot (C.shift_one _)
    rw [← (len E).rk_add (h.pair r), add_sub_cancel_left]
    exact ((len E).rk_epic (h.epic' r (hA _ (by norm_num)))).symm

variable {s : Format} {R : Screen s C E} {P : Price C} (p : R.Projects P)
include p

private theorem factor (hA : R.Pos A) (hB : R.Pos B) (a : U ⟶ A) (f g : A ⟶ B)
    (hz : a ≫ f = 0) {d} (rel : (R.view s.box).onTri f ≫ₐ d = (R.view s.box).onTri g) :
    ∃ (W : C) (r : U ⟶ W) (b : W ⟶ B), r ≫ b = a ≫ g ∧
      P.mass W ≤ len E ((R.view s.box).sample B) - (len E).rk ((R.view s.box).onTri f) := by
  obtain ⟨K, k, t⟩ := C.fiber f
  have h := p.cohom s.box
  obtain ⟨tail, one⟩ := fiber (A := A) (B := B) h (hA _).1 (hB _).1 t
  have z : (R.view s.box).onTri (k ≫ g) = 0 := by
    rw [AF.onTri_comp, ← rel, ← Mor.seq_assoc, (h.pair t).seq_eq_zero, Mor.zero_seq]
  obtain ⟨W, i, b, e, cost⟩ := p.factor (N := 1) (k ≫ g)
    (P.low_mono (p.phases hB).2 (by norm_num)) (fun j hj => tail j (by
      exact_mod_cast (by omega : -j < -1)))
  obtain ⟨l, rfl⟩ := t.lift hz
  refine ⟨W, l ≫ i, b, by rw [Category.assoc, e, Category.assoc], ?_⟩
  apply le_trans (show P.mass W ≤ 4 * P.mass W by linarith only [P.mass_nonneg W])
  simpa [z, one] using cost

theorem estimate {μ : AF C.ac E} {D : ℝ}
    (cost : ∀ W : C, len E (μ (C.pack W)) ≤ D * P.mass W)
    {S : Ac} (w : AF S C.ac) (pos : ∀ Y, R.grid.Pos (w Y)) {T} (hT : R.grid.Pos T) (d) :
    Estimate μ (R.view s.box) w T d (max D 0) := by
  intro Y U a f g z rel
  obtain ⟨W, r, b, e, c⟩ := factor p (pos Y) hT a.untri f.untri g.untri z rel
  calc
    _ = (len E).rk (μ.onTri (r ≫ b)) := by rw [e]; rfl
    _ ≤ len E (μ.sample W) := by
      erw [AF.onTri_comp]
      exact ((len E).rk_seq_le_left ..).trans ((len E).rk_le_tgt _)
    _ ≤ _ := cost W
    _ ≤ _ := mul_le_mul (le_max_left ..) c (P.mass_nonneg W) (le_max_right ..)

end OAI.NumberTheory.Langlands.LatticeModifications.Currency.Detect
