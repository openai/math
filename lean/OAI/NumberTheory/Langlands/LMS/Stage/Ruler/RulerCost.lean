module

public import OAI.NumberTheory.Langlands.LMS.Stage.StageCost
public import OAI.NumberTheory.Langlands.LMS.Stage.Ruler
import Mathlib.Tactic.Ring

/-!
# A ruler transports stage costs and their minimizers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Stage.Ruler

open EN

variable {C : Ac.{0}} [Tensor C] [Rows C] {V : Type} {n : V → ℝ}
  {S T : Stage C n} {k} (r : S.Ruler k T) {A : Row C}

abbrev site : (p : RefSite V) → Resize (S := S.sys p) 0 k (T.sys p)
  | .gen => r.gen
  | .loc v => r.loc v

theorem site_sun (p) (x : S.G A) : r.site p (S.sun p x) = T.sun p (r.gen x) := by
  cases p
  · rfl
  · exact r.solar _ x

theorem h_gen (x : S.G A) : T.ht.h (r.gen x) = ↑(k ^ 2) * S.ht.h x := by
  rw [Height.h, Height.h, r.d, mul_neg]

variable [JTheory.{0}]

theorem J_site (p) (x : S.G A) (y : S.sys p A) :
    T.J p (r.gen x) (r.site p y) = k ^ 2 * S.J p x y := by
  cases p
  · change S.G A at y
    rw [T.J_gen, S.J_gen, site]
    unfold pairing
    rw [r.gen.dist_zero, r.gen.dist_zero, r.gen.dist_eq]
    ring!
  · rw [T.J_loc, S.J_loc]
    exact r.J ..

variable (s : RefSpec V) (z : S.Refs s A)

theorem cost_gen (x : S.G A) :
    T.cost s (fun i => r.site (s.site i) (z i)) (r.gen x) = ↑(k ^ 2) * S.cost s z x := by
  have nn := EReal.coe_nonneg.mpr (sq_nonneg k)
  rw [T.cost_eq, S.cost_eq, EReal.mul_sub_of_nonneg_of_ne_top nn (EReal.coe_ne_top _),
    r.h_gen, ← EReal.coe_mul, Finset.mul_sum]
  congr 2
  exact Finset.sum_congr rfl fun _ _ => by rw [r.J_site, mul_left_comm]

theorem obj_gen (x : S.G A) :
    obj (T.cost s (fun i => r.site (s.site i) (z i))) (r.gen x) = ↑(k ^ 2) * obj (S.cost s z) x := by
  have nn := EReal.coe_nonneg.mpr (sq_nonneg k)
  rw [obj, obj, r.cost_gen, EReal.left_distrib_of_nonneg_of_ne_top nn (EReal.coe_ne_top _),
    r.gen.dist_zero, ← EReal.coe_mul, mul_pow, mul_div_assoc]
  rfl

theorem gen_minimizer [HaveHeight.{0,0}] {s : RefSpec V} (hs : s.Valid n) (z : S.Refs s A) :
    r.gen (S.minimizer s z) = T.minimizer s (fun i => r.site (s.site i) (z i)) := by
  apply (T.isHN hs _).unique
  obtain ⟨y,hy⟩ := r.gen.surjective (T.minimizer s (fun i => r.site (s.site i) (z i)))
  rw [← hy, r.obj_gen, r.obj_gen]
  exact mul_le_mul_of_nonneg_left ((S.isHN hs z).min y) (EReal.coe_nonneg.mpr (sq_nonneg k))

end OAI.NumberTheory.Langlands.LMS.Stage.Ruler
